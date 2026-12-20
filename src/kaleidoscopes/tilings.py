'''Tilings of the plane and of the hyperbolic plane, the graphs of individuals on a tiling, and the pictures.

A tiling is a set of vertices at complex positions and a set of tiles, each a list of vertices. Four graphs of
individuals come from a tiling.
  face_edge     the individuals are the tiles, with tiles sharing an edge as neighbors
  face_vertex   the individuals are the tiles, with tiles sharing a vertex as neighbors
  vert_edge     the individuals are the vertices, with the two ends of an edge as neighbors
  vert_face     the individuals are the vertices, with vertices of a common tile as neighbors
A patch of a Euclidean tiling is a disc of tiles about the origin. The patch has about 30,000 tiles or vertices.
A disc of a hyperbolic tiling {p,q} in the Poincare model has the central p-gon and every tile within a number
of layers, where a layer adds every tile sharing a vertex with the earlier tiles. Individuals on the rim of a
patch have fewer neighbors.

The pictures label every pixel with the individual drawn there, or -1 for no individual.
'''

import cmath
import math
from collections import defaultdict

import numpy as np
from PIL import Image, ImageDraw
from scipy.spatial import cKDTree

from kaleidoscopes import graphs

SQ3 = math.sqrt(3)
PHI = (1 + math.sqrt(5)) / 2
KINDS = ('face_edge', 'face_vertex', 'vert_edge', 'vert_face')


def signed_area(z):
  '''The signed area of the polygon with the corners z, positive for a counterclockwise polygon.'''
  return 0.5 * np.sum(z.real * np.roll(z.imag, -1) - np.roll(z.real, -1) * z.imag)


def convex(z):
  '''True for a counterclockwise convex polygon with the corners z.'''
  d = np.roll(z, -1) - z
  cross = d.real * np.roll(d.imag, -1) - d.imag * np.roll(d.real, -1)
  return bool(np.all(cross > -1e-9))


def trace_faces(P, nbrs):
  '''The bounded faces of a plane straight-line graph with the vertex positions P, counterclockwise.'''
  order, where = [], []
  for v in range(len(P)):
    ns = np.array(nbrs[v], dtype=np.int64)
    if len(ns):
      ns = ns[np.argsort(np.angle(P[ns] - P[v]))]
    order.append(ns.tolist())
    where.append({u: i for i, u in enumerate(order[v])})
  seen, faces = set(), []
  for v in range(len(P)):
    for u in order[v]:
      if (v, u) in seen:
        continue
      f, a, b = [], v, u
      while (a, b) not in seen:
        seen.add((a, b))
        f.append(a)
        c = order[b][(where[b][a] - 1) % len(order[b])]
        a, b = b, c
      if 3 <= len(f) <= 24 and signed_area(P[f]) > 1e-9:
        faces.append(f)
  return faces


class Tiling:
  '''Vertices at the complex positions P and tiles stored as lists of vertices.'''

  def __init__(self, P, faces):
    self.P = np.asarray(P, dtype=complex)
    self.faces = [list(map(int, f)) for f in faces]

  @classmethod
  def from_edges(cls, P, edges, radius):
    '''The convex faces of the plane graph of the edges between the vertices within radius.'''
    P = np.asarray(P, dtype=complex)
    keep = np.abs(P) <= radius
    new = np.full(len(P), -1, np.int64)
    new[keep] = np.arange(keep.sum())
    nb = [set() for _ in range(keep.sum())]
    for a, b in edges:
      if keep[a] and keep[b] and a != b:
        nb[new[a]].add(int(new[b]))
        nb[new[b]].add(int(new[a]))
    Q = P[keep]
    faces = [f for f in trace_faces(Q, [sorted(s) for s in nb]) if convex(Q[f])]
    return cls(Q, faces).compact()

  def compact(self):
    '''The same tiles with the vertices outside every tile removed.'''
    used = sorted({v for f in self.faces for v in f})
    new = {v: i for i, v in enumerate(used)}
    return Tiling(self.P[used], [[new[v] for v in f] for f in self.faces])

  def cut(self, radius):
    '''The tiles with every corner within the distance radius of the origin.'''
    return Tiling(self.P, [f for f in self.faces if np.abs(self.P[f]).max() <= radius]).compact()

  def centroids(self):
    return np.array([self.P[f].mean() for f in self.faces])

  def edges(self):
    '''The edges of the tiles as sorted pairs of vertices.'''
    es = set()
    for f in self.faces:
      for a, b in zip(f, f[1:] + f[:1]):
        es.add((min(a, b), max(a, b)))
    return sorted(es)

  def medial(self):
    '''The tiling whose vertices are the midpoints of the edges, with an edge between consecutive edges of a tile.'''
    es = self.edges()
    eid = {e: i for i, e in enumerate(es)}
    M = np.array([(self.P[a] + self.P[b]) / 2 for a, b in es])
    links = []
    for f in self.faces:
      k = len(f)
      for i in range(k):
        e1 = (min(f[i], f[(i + 1) % k]), max(f[i], f[(i + 1) % k]))
        e2 = (min(f[(i + 1) % k], f[(i + 2) % k]), max(f[(i + 1) % k], f[(i + 2) % k]))
        links.append((eid[e1], eid[e2]))
    return Tiling.from_edges(M, links, np.abs(self.P).max() - 2)

  def truncate(self, s):
    '''The tiling with every vertex v cut off at the fraction s of every edge from v.'''
    key, pts, links = {}, [], []

    def half_edge(v, u):
      if (v, u) not in key:
        key[(v, u)] = len(pts)
        pts.append(self.P[v] + s * (self.P[u] - self.P[v]))
      return key[(v, u)]

    for f in self.faces:
      k = len(f)
      for i in range(k):
        a, b, c = f[i - 1], f[i], f[(i + 1) % k]
        links.append((half_edge(b, a), half_edge(b, c)))
        links.append((half_edge(b, c), half_edge(c, b)))
    return Tiling.from_edges(np.array(pts), links, np.abs(self.P).max() - 2)

  def graph(self, kind):
    '''The graph of individuals of the kind kind, one of KINDS, and the positions of the individuals.'''
    if kind == 'vert_edge':
      nb = [set() for _ in self.P]
      for a, b in self.edges():
        nb[a].add(b)
        nb[b].add(a)
      return graphs.from_sets(nb), self.P
    if kind == 'vert_face':
      nb = [set() for _ in self.P]
      for f in self.faces:
        for a in f:
          nb[a].update(x for x in f if x != a)
      return graphs.from_sets(nb), self.P
    by = defaultdict(list)
    for fi, f in enumerate(self.faces):
      if kind == 'face_edge':
        for a, b in zip(f, f[1:] + f[:1]):
          by[(min(a, b), max(a, b))].append(fi)
      elif kind == 'face_vertex':
        for v in f:
          by[v].append(fi)
      else:
        raise ValueError(kind)
    nb = [set() for _ in self.faces]
    for fs in by.values():
      for x in fs:
        nb[x].update(y for y in fs if y != x)
    return graphs.from_sets(nb), self.centroids()


# ----------------------------------------------------------------------------------------------- Euclidean tilings
def square(R):
  '''The tiling by unit squares centered at the integer points, with the squares within radius R.'''
  m = int(R) + 2
  pts, idx = [], {}
  for i in range(-m, m + 1):
    for j in range(-m, m + 1):
      idx[(i, j)] = len(pts)
      pts.append(complex(i + 0.5, j + 0.5))
  edges = [(idx[(i, j)], idx[(i + 1, j)]) for i in range(-m, m) for j in range(-m, m + 1)]
  edges += [(idx[(i, j)], idx[(i, j + 1)]) for i in range(-m, m + 1) for j in range(-m, m)]
  return Tiling.from_edges(np.array(pts), edges, R)


def triangular(R):
  '''The tiling by unit equilateral triangles with a vertex at the origin, with the triangles within radius R.'''
  a2 = complex(0.5, SQ3 / 2)
  m = int(2 * R / SQ3) + 3
  pts, idx = [], {}
  for i in range(-2 * m, 2 * m + 1):
    for j in range(-m, m + 1):
      z = i + j * a2
      if abs(z) <= R + 2:
        idx[(i, j)] = len(pts)
        pts.append(z)
  edges = []
  for (i, j), k in idx.items():
    for di, dj in ((1, 0), (0, 1), (-1, 1)):
      q = idx.get((i + di, j + dj))
      if q is not None:
        edges.append((k, q))
  return Tiling.from_edges(np.array(pts), edges, R)


def squares_octagons(R):
  '''The tiling by squares and regular octagons, with an octagon centered at the origin, within radius R.'''
  return square(R + 4).truncate(1 / (2 + math.sqrt(2))).cut(R)


def kagome(R):
  '''The tiling with two triangles and two hexagons at every vertex, a hexagon centered at the origin.'''
  return triangular(R + 6).medial().cut(R)


def robinson_triangles(k):
  '''The Robinson triangles (color, apex, base end, base end) after k deflations of a wheel of ten triangles.'''
  tris = []
  for i in range(10):
    B = cmath.rect(1, (2 * i - 1) * math.pi / 10)
    C = cmath.rect(1, (2 * i + 1) * math.pi / 10)
    if i % 2 == 0:
      B, C = C, B
    tris.append((0, 0j, B, C))
  for _ in range(k):
    out = []
    for col, A, B, C in tris:
      if col == 0:
        P = A + (B - A) / PHI
        out += [(0, C, P, B), (1, P, C, A)]
      else:
        Q = B + (A - B) / PHI
        R = B + (C - B) / PHI
        out += [(1, R, C, A), (1, Q, R, B), (0, R, Q, A)]
    tris = out
  return tris


def penrose_rhombi(k):
  '''The rhombus tiling of Penrose after k deflations, with edges of length about 1 and fivefold symmetry.

  Two Robinson triangles with a common base form one rhombus. Half rhombi on the rim are dropped.
  '''
  scale = PHI**k
  keys, verts = {}, []

  def vid(z):
    key = (round(z.real * scale * 1e6), round(z.imag * scale * 1e6))
    if key not in keys:
      keys[key] = len(verts)
      verts.append(z * scale)
    return keys[key]

  halves = defaultdict(list)
  for col, A, B, C in robinson_triangles(k):
    a, b, c = vid(A), vid(B), vid(C)
    halves[(min(b, c), max(b, c))].append(a)
  tiles = [(h[0], b, h[1], c) for (b, c), h in halves.items() if len(h) == 2]
  return Tiling(np.array(verts), tiles).compact()


def penrose(R):
  '''The rhombus tiling of Penrose within radius R, with the center of fivefold symmetry at the origin.'''
  k = 4
  while 1.618**k < R / 1.2:
    k += 1
  return penrose_rhombi(k + 1).cut(R)


def patch(build, size=30000):
  '''The patch build(R) with about size tiles or vertices: R = 30 (size/m)^(1/2), m the size of build(30).'''
  t30 = build(30)
  m = min(len(t30.P), len(t30.faces))
  return build(30 * math.sqrt(size / m))


# ---------------------------------------------------------------------------------------------- hyperbolic discs
def _mobius(a, z):
  '''The isometry of the Poincare disc with the image 0 of the point a.'''
  return (z - a) / (1 - np.conj(a) * z)


def _mobius_inv(a, z):
  return (z + a) / (1 + np.conj(a) * z)


class _PointSet:
  '''Points of the plane identified up to a distance of about 1e-9.'''

  def __init__(self):
    self.index = {}

  def find(self, z):
    kx, ky = round(z.real * 1e9), round(z.imag * 1e9)
    for dx in (-1, 0, 1):
      for dy in (-1, 0, 1):
        i = self.index.get((kx + dx, ky + dy))
        if i is not None:
          return i
    return None

  def add(self, z):
    i = self.find(z)
    if i is None:
      i = self.index[(round(z.real * 1e9), round(z.imag * 1e9))] = len(self.index)
    return i


def hyperbolic_disc(p, q, layers):
  '''The disc of the regular tiling {p,q} of the hyperbolic plane with q p-gons at every vertex.

  The central p-gon has a corner at the angle pi/p. Every layer adds the tiles sharing a vertex with the tiles
  of the earlier layers, obtained by the rotations about the vertex by 2 pi j/q.
  '''
  R = np.arccosh(1 / (np.tan(np.pi / p) * np.tan(np.pi / q)))
  first = np.tanh(R / 2) * np.exp(1j * np.pi * (2 * np.arange(p) + 1) / p)
  centers, tiles = _PointSet(), [first]
  centers.add(first.mean())
  front = [first]
  for _ in range(layers):
    new = []
    for z in front:
      for v in z:
        for j in range(1, q):
          y = _mobius_inv(v, np.exp(2j * np.pi * j / q) * _mobius(v, z))
          if centers.find(y.mean()) is None:
            centers.add(y.mean())
            tiles.append(y)
            new.append(y)
    front = new
  corners, P = _PointSet(), []
  faces = []
  for z in tiles:
    f = []
    for v in z:
      i = corners.add(v)
      if i == len(P):
        P.append(v)
      f.append(i)
    faces.append(f)
  return Tiling(np.array(P), faces)


# ------------------------------------------------------------------------------------- lattices in coordinates
def square_board(n):
  '''The n x n board with eight neighbors. Individual row * n + col sits at row row and column col.'''
  nb = []
  for r in range(n):
    for c in range(n):
      nb.append([(r + a) * n + c + e for a in (-1, 0, 1) for e in (-1, 0, 1)
                 if (a or e) and 0 <= r + a < n and 0 <= c + e < n])
  return graphs.from_sets(nb)


def squares_octagons_neighbors(v):
  '''Tiles sharing an edge in the tiling by squares and octagons, with the octagons centered at the points with
  even coordinates and the squares centered at the points with odd coordinates.'''
  x, y = v
  if x % 2 == 0:
    return [(x + a, y + c) for a, c in ((2, 0), (-2, 0), (0, 2), (0, -2), (1, 1), (1, -1), (-1, 1), (-1, -1))]
  return [(x + a, y + c) for a, c in ((1, 1), (1, -1), (-1, 1), (-1, -1))]


def squares_octagons_norm2(v):
  '''The squared Euclidean distance of the tile center v from the origin, in units of the coordinates.'''
  return v[0] * v[0] + v[1] * v[1]


TRIANGULAR12 = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2), (2, -1))


def triangular12_neighbors(v):
  '''The 12 nearest vertices of the vertex v = (i, j) at i + j e^{i pi/3} of the triangular lattice.'''
  return [(v[0] + a, v[1] + c) for a, c in TRIANGULAR12]


def triangular_norm2(v):
  '''The squared Euclidean distance of the vertex v = (i, j) from the origin.'''
  return v[0] * v[0] + v[0] * v[1] + v[1] * v[1]


# ------------------------------------------------------------------------------------------------------ pictures
def _fill_labels(polygons, px):
  '''Labels of the pixels of a px x px picture with the polygons drawn in order, in pixel units.'''
  im = Image.new('RGB', (px, px), (255, 255, 255))
  draw = ImageDraw.Draw(im)
  for i, poly in enumerate(polygons):
    draw.polygon(poly, fill=(i & 255, (i >> 8) & 255, (i >> 16) & 255))
  a = np.asarray(im).astype(np.int64)
  lab = a[..., 0] | (a[..., 1] << 8) | (a[..., 2] << 16)
  lab[(a == 255).all(axis=2)] = -1
  return lab


def label_tiles(t, px, half):
  '''Labels of the tiles of a Euclidean tiling in a px x px picture of the square [-half, half]^2.'''
  sc = px / (2 * half)
  return _fill_labels([[((c.real + half) * sc, (half - c.imag) * sc) for c in t.P[f]] for f in t.faces], px)


def geodesic(z1, z2, m=12):
  '''The m + 1 points at equal hyperbolic spacing on the geodesic from z1 to z2 in the Poincare disc.'''
  w2 = _mobius(z1, z2)
  r = np.abs(w2)
  w = np.tanh(np.linspace(0, 1, m + 1) * np.arctanh(r)) / r * w2
  return _mobius_inv(z1, w)


def label_tiles_disc(t, px):
  '''Labels of the tiles of a hyperbolic disc in a px x px picture of the Poincare disc, with geodesic edges.'''
  sc = px / 2.0
  polys = []
  for f in t.faces:
    z = t.P[f]
    pts = np.concatenate([geodesic(z[i], z[(i + 1) % len(z)])[:-1] for i in range(len(z))])
    polys.append([((c.real + 1) * sc, (1 - c.imag) * sc) for c in pts])
  return _fill_labels(polys, px)


def label_nearest(pos, px, half, maxd):
  '''Labels of the nearest individual within maxd of every pixel of a picture of the square [-half, half]^2.'''
  xs = (np.arange(px) + 0.5) / px * 2 * half - half
  X, Y = np.meshgrid(xs, -xs)
  d, idx = cKDTree(np.c_[pos.real, pos.imag]).query(np.c_[X.ravel(), Y.ravel()])
  idx[d > maxd] = -1
  return idx.reshape(px, px)


def label_nearest_disc(pos, px):
  '''Labels of the nearest individual of every pixel of a picture of the Poincare disc, -1 outside the patch.'''
  xs = (np.arange(px) + 0.5) / px * 2 - 1
  X, Y = np.meshgrid(xs, -xs)
  Z = X + 1j * Y
  _, idx = cKDTree(np.c_[pos.real, pos.imag]).query(np.c_[Z.real.ravel(), Z.imag.ravel()])
  idx = idx.reshape(px, px)
  idx[np.abs(Z) > np.abs(pos).max() + 0.002] = -1
  return idx


def frame(lab, prev, cur):
  '''The picture as palette indices 2 prev + cur of the strategies of two generations, and 4 for no individual.'''
  code = 2 * np.asarray(prev, np.uint8) + np.asarray(cur, np.uint8)
  return np.where(lab >= 0, code[np.maximum(lab, 0)], 4).astype(np.uint8)


# --------------------------------------------------------------------------------------------- initial states
def median_spacing(g, pos):
  '''The median Euclidean distance between neighbors.'''
  rows = np.repeat(np.arange(g.n), np.diff(g.indptr))
  return float(np.median(np.abs(pos[g.indices] - pos[rows])))


def central(pos, radius=0.0):
  '''The individuals within the distance radius of the origin, or the individuals nearest the origin if none.'''
  r = np.abs(pos)
  inside = r <= radius * (1 + 1e-6)
  return inside if inside.any() else r <= r.min() * (1 + 1e-6) + 1e-12
