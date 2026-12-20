'''The graphs and the reflection groups of Figs. S3 and S4.

A reflection group is given by integer simple roots. A lattice graph has integer points as vertices. The
lattices D_4, E_6, E_7, E_8 and the roots of F_4, E_6, E_7, E_8 are scaled by 2, and the diamond graph is scaled
by 4. Every point, every neighbor offset, and every reflection is then integral. The sphere of Fig. S3 is the
icosahedron with each face divided into nu^2 triangles, with the vertices pushed to the unit sphere.
'''

import itertools

import numpy as np
from scipy.spatial import ConvexHull, cKDTree

PHI = (1 + 5**0.5) / 2

E8_SIMPLE = [
  [1, -1, -1, -1, -1, -1, -1, 1],
  [2, 2, 0, 0, 0, 0, 0, 0],
  [-2, 2, 0, 0, 0, 0, 0, 0],
  [0, -2, 2, 0, 0, 0, 0, 0],
  [0, 0, -2, 2, 0, 0, 0, 0],
  [0, 0, 0, -2, 2, 0, 0, 0],
  [0, 0, 0, 0, -2, 2, 0, 0],
  [0, 0, 0, 0, 0, -2, 2, 0],
]
F4_SIMPLE = [[0, 2, -2, 0], [0, 0, 2, -2], [0, 0, 0, 2], [1, -1, -1, -1]]
TETRAHEDRON = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]
HALF_EVEN = [s for s in itertools.product((1, -1), repeat=4) if s.count(-1) % 2 == 0]


def simple_roots(name):
  '''Integer simple roots of the root system name, one of 'An', 'Bn', 'Dn', 'E6', 'E7', 'E8', 'F4'.

  A_n is in the plane of coordinate sum 0 of Z^(n+1). The simple roots of E_6 and E_7 are the first 6 and the
  first 7 simple roots of E_8.
  '''
  kind, n = name[0], int(name[1:])
  if kind == 'A':
    S = np.zeros((n, n + 1), np.int64)
    for i in range(n):
      S[i, i], S[i, i + 1] = 1, -1
  elif kind in 'BD':
    S = np.zeros((n, n), np.int64)
    for i in range(n - 1):
      S[i, i], S[i, i + 1] = 1, -1
    S[n - 1, n - 1] = 1
    if kind == 'D':
      S[n - 1, n - 2] = 1
  elif kind == 'E':
    S = np.array(E8_SIMPLE[:n], np.int64)
  else:
    assert name == 'F4'
    S = np.array(F4_SIMPLE, np.int64)
  return S


def reflect(P, a):
  '''The points P reflected in the hyperplane perpendicular to the root a, asserted to be integral.'''
  P, a = np.asarray(P, np.int64), np.asarray(a, np.int64)
  c2 = 2 * (P @ a)
  assert not (c2 % (a @ a)).any()
  return P - np.outer(c2 // (a @ a), a)


def roots(S):
  '''Every root of the root system with the simple roots S, the closure of S under the simple reflections.'''
  found = {tuple(r) for r in S.tolist()}
  new = list(found)
  while new:
    images = {tuple(r) for a in S for r in reflect(new, a).tolist()}
    new = list(images - found)
    found |= images
  return np.array(sorted(found), np.int64)


class Lattice:
  '''A graph on integer points with the neighbors x + o for the neighbor offsets o.

  With alternating=True the points with an odd first coordinate have the neighbors x - o, as in the diamond
  graph. contains(P) is True for the points P of the graph.
  '''

  def __init__(self, offsets, contains, alternating=False):
    self.offsets = np.array(offsets, np.int64)
    self.contains = contains
    self.alternating = alternating
    self.degree, self.dim = self.offsets.shape

  def neighbors(self, P):
    '''The neighbors of the points P, an array of shape (len(P), degree, dim).'''
    P = np.asarray(P, np.int64)
    sign = 1 - 2 * (P[:, 0] & 1) if self.alternating else np.ones(len(P), np.int64)
    return P[:, None, :] + sign[:, None, None] * self.offsets[None, :, :]


def diamond():
  '''The diamond graph scaled by 4, with 4 neighbors.

  The points are the points of Z^3 with even coordinates and a coordinate sum divisible by 4, together with the
  same points shifted by (1, 1, 1). Neighbors differ by +-1 in every coordinate.
  '''

  def contains(P):
    odd, s = P & 1, P.sum(-1) % 4
    return ((odd == 0).all(-1) & (s == 0)) | ((odd == 1).all(-1) & (s == 3))

  return Lattice(TETRAHEDRON, contains, alternating=True)


def cubic4(degree):
  '''Z^4 with the 8 nearest points or with the 80 points of the cube [-1, 1]^4 as neighbors.'''
  if degree == 8:
    offsets = np.concatenate([np.eye(4, dtype=np.int64), -np.eye(4, dtype=np.int64)])
  else:
    offsets = [o for o in itertools.product((-1, 0, 1), repeat=4) if any(o)]
  return Lattice(offsets, lambda P: np.ones(len(P), bool))


def root_lattice(name):
  '''The root lattice A4, D4, E6, E7, or E8 with the roots as neighbors.

  D_4, E_6, E_7, E_8 are scaled by 2. E_8 has the points with all coordinates even or all coordinates odd and a
  coordinate sum divisible by 4. E_7 has the points of E_8 with x_7 + x_8 = 0, and E_6 has the points of E_7
  with x_6 = x_7.
  '''
  if name == 'A4':
    return Lattice(roots(simple_roots('A4')), lambda P: P.sum(-1) == 0)
  if name == 'D4':
    return Lattice(2 * roots(simple_roots('D4')), lambda P: ((P & 1) == 0).all(-1) & (P.sum(-1) % 4 == 0))

  def contains(P):
    odd = P & 1
    inside = ((odd == 0).all(-1) | (odd == 1).all(-1)) & (P.sum(-1) % 4 == 0)
    if name in ('E6', 'E7'):
      inside &= P[:, 6] + P[:, 7] == 0
    if name == 'E6':
      inside &= P[:, 5] == P[:, 6]
    return inside

  return Lattice(roots(simple_roots(name)), contains)


def icosahedron():
  '''The 12 vertices (0, +-1, +-phi), (+-1, +-phi, 0), (+-phi, 0, +-1) of the icosahedron and the 20 faces.

  A vertex coordinate a + c phi is stored as the integer pair (a, c), in an array of shape (12, 3, 2).
  '''
  V = []
  for s1 in (1, -1):
    for s2 in (1, -1):
      V += [((0, 0), (s1, 0), (0, s2)), ((s1, 0), (0, s2), (0, 0)), ((0, s1), (0, 0), (s2, 0))]
  V = np.array(V, np.int64)
  X = V[..., 0] + PHI * V[..., 1]

  def side(i, j):
    return abs(((X[i] - X[j]) ** 2).sum() - 4) < 1e-9

  triples = itertools.combinations(range(12), 3)
  faces = [f for f in triples if all(side(i, j) for i, j in itertools.combinations(f, 2))]
  assert len(faces) == 20
  return V, faces


def sphere(nu):
  '''The icosahedron with each face divided into nu^2 triangles, with the vertices pushed to the unit sphere.

  The result is the positions X of the N = 10 nu^2 + 2 vertices, the sorted edges, and the 12 vertices of the
  icosahedron. The vertex i A + j B + k C of the face ABC with i + j + k = nu has exact coordinates in the
  integers and phi, so the vertices on a common edge of two faces are identified without rounding.
  '''
  V, faces = icosahedron()
  index, points, edges = {}, [], set()
  for A, B, C in faces:
    local = {}
    for i in range(nu + 1):
      for j in range(nu + 1 - i):
        key = tuple((i * V[A] + j * V[B] + (nu - i - j) * V[C]).ravel().tolist())
        if key not in index:
          index[key] = len(points)
          points.append(key)
        local[(i, j)] = index[key]
    for (i, j), p in local.items():
      for di, dj in ((1, 0), (0, 1), (1, -1)):
        q = local.get((i + di, j + dj))
        if q is not None:
          edges.add((min(p, q), max(p, q)))
  P = np.array(points, np.int64).reshape(-1, 3, 2)
  X = P[..., 0] + PHI * P[..., 1]
  X /= np.linalg.norm(X, axis=1)[:, None]
  edges = np.array(sorted(edges), np.int64)
  degree = np.bincount(edges.ravel(), minlength=len(X))
  assert len(X) == 10 * nu**2 + 2 and len(edges) == 30 * nu**2
  assert (degree == 5).sum() == 12 and ((degree == 5) | (degree == 6)).all()
  return X, edges, np.flatnonzero(degree == 5)


def mirrors(X, edges, corners):
  '''The 15 mirrors of the icosahedron as permutations sigma of the vertices with the positions X.

  A mirror is the plane through the center perpendicular to the line from the center to the midpoint of an
  edge of the icosahedron, with the vertices corners of the sphere as the vertices of the icosahedron. sigma[v]
  is the vertex at the mirror image of the position of v. Every sigma is asserted to be an involution and an
  automorphism of the graph.
  '''
  tree = cKDTree(X)
  E = {tuple(e) for e in edges.tolist()}
  C = X[corners]
  d = np.linalg.norm(C[:, None] - C[None], axis=-1)
  normals = []
  for i, j in zip(*np.nonzero(np.triu(d < 1.01 * d[d > 0].min(), 1))):
    m = (C[i] + C[j]) / np.linalg.norm(C[i] + C[j])
    if not any(abs(abs(m @ q) - 1) < 1e-9 for q in normals):
      normals.append(m)
  assert len(normals) == 15
  out = []
  for m in normals:
    dist, sigma = tree.query(X - 2 * np.outer(X @ m, m))
    assert dist.max() < 1e-9 and (sigma[sigma] == np.arange(len(X))).all()
    assert {tuple(sorted(e)) for e in sigma[edges].tolist()} == E
    out.append(sigma)
  return out


def group_order(perms, points):
  '''The order of the permutation group generated by perms, from the action on the given points.

  The action of the mirror group on the 12 vertices of the icosahedron is faithful.
  '''
  where = {int(p): k for k, p in enumerate(points)}
  gens = [tuple(where[int(sigma[p])] for p in points) for sigma in perms]
  found = {tuple(range(len(points)))}
  new = list(found)
  while new:
    images = {tuple(g[i] for i in h) for h in new for g in gens}
    new = list(images - found)
    found |= images
  return len(found)


def front_cells(xyz, zmin=0.02):
  '''The cells of the vertices with z > zmin seen along the z axis, and the indices of the vertices.

  xyz are the positions of the vertices of a sphere. The cell of a vertex is the polygon of the centers of the
  triangles at the vertex, projected to the plane z = 0. The last corner of a cell with five corners is repeated.
  '''
  tri = ConvexHull(xyz).simplices
  center = xyz[tri].mean(1)
  center /= np.linalg.norm(center, axis=1)[:, None]
  front = np.flatnonzero(xyz[:, 2] > zmin)
  at = [[] for _ in xyz]
  for f, corners in enumerate(tri):
    for v in corners:
      at[v].append(f)
  cells = np.empty((len(front), 6, 2))
  for k, v in enumerate(front):
    Q = center[at[v], :2]
    dx, dy = (Q - xyz[v, :2]).T
    Q = Q[np.argsort(np.arctan2(dy, dx))]
    cells[k] = np.concatenate([Q, Q[-1:].repeat(6 - len(Q), 0)])
  return cells, front
