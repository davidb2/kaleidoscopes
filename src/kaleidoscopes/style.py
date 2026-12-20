'''Figure style: fonts, the four colors of a state, axes placed in inches, and the saving of panels and figures.

In a panel notebook, one panel is drawn on a canvas of the full figure size, at the final position of the panel.
The panel is saved with save_panel. The pixel offset of the panel is stored in the PNG. In a figure notebook,
every panel PNG is placed at the stored offset with assemble. The panel letters are added, and the figure is saved.
'''

import io

import matplotlib

matplotlib.use('Agg')

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import Patch
from matplotlib.transforms import Bbox
from PIL import Image, ImageOps
from PIL.PngImagePlugin import PngInfo

DPI = 600
COLW = 3.375  # inches, one column of Physical Review Letters
MIN_PT = 6.0  # smallest font size at print size

# The color of an individual depends on the strategy in the previous generation and in the current generation.
# Index 2 * prev + cur with 1 for a cooperator: red D after D, green C after D, yellow D after C, blue C after C.
PALETTE = np.array([(225, 45, 35), (20, 150, 60), (250, 210, 0), (30, 60, 200)], dtype=np.uint8)
RED, GREEN, YELLOW, BLUE = (PALETTE[i] / 255 for i in range(4))
WHITE = np.ones(3)
INK, INK2, MUTED, GRID = '#1b1b1b', '#4a4a4a', '#8a8a8a', '#e6e6e6'

plt.rcParams.update(
  {
    'font.family': 'DejaVu Sans',
    'font.size': 6.5,
    'axes.titlesize': 6.5,
    'axes.labelsize': 6.5,
    'xtick.labelsize': 6.0,
    'ytick.labelsize': 6.0,
    'legend.fontsize': 6.2,
    'axes.edgecolor': INK2,
    'axes.labelcolor': INK,
    'xtick.color': INK2,
    'ytick.color': INK2,
    'axes.linewidth': 0.5,
    'xtick.major.width': 0.5,
    'ytick.major.width': 0.5,
    'xtick.major.size': 2.0,
    'ytick.major.size': 2.0,
    'xtick.minor.size': 1.2,
    'ytick.minor.size': 1.2,
    'xtick.major.pad': 1.5,
    'ytick.major.pad': 1.5,
    'lines.linewidth': 0.9,
    'legend.frameon': False,
    'pdf.fonttype': 42,
    'axes.titlepad': 2.0,
  }
)


def picture(prev, cur):
  '''RGB image of a state: one pixel per individual, colored by the strategies in two consecutive generations.

  prev and cur are boolean arrays of equal shape with True for a cooperator.
  '''
  return PALETTE[2 * np.asarray(prev, np.int64) + np.asarray(cur, np.int64)]


def axes_at(fig, x, y, w, h):
  '''Axes of w by h inches whose top-left corner is (x, y) inches from the top-left corner of the figure.'''
  W, H = fig.get_size_inches()
  return fig.add_axes([x / W, 1 - (y + h) / H, w / W, h / H])


def fig_xy(fig, x, y):
  '''Figure coordinates of the point (x, y) inches from the top-left corner of the figure.'''
  W, H = fig.get_size_inches()
  return x / W, 1 - y / H


def letter(fig, x, y, s, size=9.0):
  '''Bold panel letter whose top-left corner is (x, y) inches from the top-left corner of the figure.'''
  fig.text(*fig_xy(fig, x, y), s, fontsize=size, fontweight='bold', va='top', ha='left', color='k')


def clean(ax, keep=('left', 'bottom')):
  '''Hide every spine of ax except the spines named in keep.'''
  for s in ('left', 'right', 'top', 'bottom'):
    ax.spines[s].set_visible(s in keep)


def raster(ax, img, min_px=1400, **kw):
  '''Draw an RGB image without resampling.

  An image with fewer than min_px pixels on the longer side is first enlarged by an integer factor. The enlarged
  pixels are sharp in a PDF viewer.
  '''
  img = np.asarray(img)
  if img.dtype != np.uint8:
    img = (np.clip(img, 0, 1) * 255).round().astype(np.uint8)
  k = max(1, int(np.ceil(min_px / max(img.shape[:2]))))
  if k > 1:
    img = img.repeat(k, 0).repeat(k, 1)
  kw.setdefault('extent', (-0.5, img.shape[1] / k - 0.5, img.shape[0] / k - 0.5, -0.5))
  ax.imshow(img, interpolation='none', **kw)


def four_color_legend(ax_or_fig, loc='upper center', bbox=None, ncol=2, **kw):
  '''Legend of the four colors of picture.'''
  h = [
    Patch(fc=BLUE, label='C after C'),
    Patch(fc=RED, label='D after D'),
    Patch(fc=YELLOW, label='D after C'),
    Patch(fc=GREEN, label='C after D'),
  ]
  kw.setdefault('columnspacing', 1.0)
  return ax_or_fig.legend(
    handles=h,
    loc=loc,
    bbox_to_anchor=bbox,
    ncol=ncol,
    handlelength=1.0,
    handleheight=1.0,
    handletextpad=0.4,
    **kw,
  )


def _texts(fig):
  '''Every visible non-empty text of fig: figure texts, titles, axis labels, tick labels, and legend texts.'''
  out = list(fig.texts)
  legs = list(fig.legends)
  for ax in fig.axes:
    out += [ax.title, ax._left_title, ax._right_title] + list(ax.texts)
    if ax.get_legend() is not None:
      legs.append(ax.get_legend())
    if ax.axison:
      for axis in (ax.xaxis, ax.yaxis):
        if axis.get_visible():
          out.append(axis.label)
          lo, hi = sorted(axis.get_view_interval())
          for tick in axis.get_major_ticks():
            if tick.get_visible() and lo - 1e-9 <= tick.get_loc() <= hi + 1e-9:
              out += [t for t in (tick.label1, tick.label2) if t.get_visible()]
  for leg in legs:
    out += list(leg.get_texts()) + [leg.get_title()]
  return [t for t in out if t.get_visible() and t.get_text().strip()]


def audit(fig):
  '''A ValueError is raised for a text below MIN_PT points, a text outside the figure, or two overlapping texts.'''
  fig.canvas.draw()
  r = fig.canvas.get_renderer()
  fb = fig.bbox
  problems, boxes = [], []
  for t in _texts(fig):
    if t.get_fontsize() < MIN_PT - 1e-9:
      problems.append(f'{t.get_fontsize():.1f} pt: {t.get_text()!r}')
    bb = t.get_window_extent(r)
    if bb.x0 < fb.x0 - 0.5 or bb.x1 > fb.x1 + 0.5 or bb.y0 < fb.y0 - 0.5 or bb.y1 > fb.y1 + 0.5:
      problems.append(f'outside the figure: {t.get_text()!r}')
    boxes.append((t, bb.shrunk(0.98, 0.9)))
  for i in range(len(boxes)):
    for j in range(i + 1, len(boxes)):
      if boxes[i][1].overlaps(boxes[j][1]):
        problems.append(f'overlap: {boxes[i][0].get_text()!r} / {boxes[j][0].get_text()!r}')
  if problems:
    raise ValueError('layout: ' + '; '.join(problems))


def save_panel(fig, name, pad=0.03):
  '''Save name.png and name.pdf cropped to the drawn panel, and close fig.

  The pixel offset of the crop in the figure is stored in the PNG and is read by assemble.
  '''
  audit(fig)
  r = fig.canvas.get_renderer()
  boxes = [a.get_tightbbox(r) for a in fig.axes] + [t.get_window_extent(r) for t in fig.texts]
  boxes += [lg.get_window_extent(r) for lg in fig.legends]
  bb = Bbox.union([b for b in boxes if b is not None and b.width > 0])
  bb = bb.transformed(fig.dpi_scale_trans.inverted())
  w, h = fig.get_size_inches()
  x0 = max(0, int(np.floor((bb.x0 - pad) * DPI)))
  y0 = max(0, int(np.floor((bb.y0 - pad) * DPI)))
  x1 = min(round(w * DPI), int(np.ceil((bb.x1 + pad) * DPI)))
  y1 = min(round(h * DPI), int(np.ceil((bb.y1 + pad) * DPI)))
  buf = io.BytesIO()
  fig.savefig(buf, format='png', dpi=DPI, transparent=True)
  im = Image.open(buf)
  meta = PngInfo()
  meta.add_text('Offset', f'{x0},{y0}')
  im.crop((x0, im.height - y1, x1, im.height - y0)).save(name + '.png', pnginfo=meta, dpi=(DPI, DPI))
  bbox = Bbox([[x0 / DPI, y0 / DPI], [x1 / DPI, y1 / DPI]])
  fig.savefig(name + '.pdf', dpi=DPI, bbox_inches=bbox, metadata={'CreationDate': None})
  plt.close(fig)
  return show(name + '.png')


def assemble(size, panels):
  '''A figure of the given size in inches with every panel PNG placed at the stored pixel offset.'''
  fig = plt.figure(figsize=size, dpi=DPI)
  for path in panels:
    im = Image.open(path)
    x0, y0 = (int(v) for v in im.info['Offset'].split(','))
    fig.figimage(np.asarray(im), xo=x0, yo=y0, origin='upper', zorder=1)
  return fig


def save_figure(fig, name, pad=0.05):
  '''Save name.png and name.pdf at 600 dpi, cropped to the drawn pixels plus a white border of pad inches.'''
  buf = io.BytesIO()
  fig.savefig(buf, format='png', dpi=DPI)
  plt.close(fig)
  im = Image.open(buf).convert('RGB')
  im = im.crop(ImageOps.invert(im).getbbox())
  im = ImageOps.expand(im, border=round(pad * DPI), fill='white')
  im.save(name + '.png', dpi=(DPI, DPI))
  page = plt.figure(figsize=(im.width / DPI, im.height / DPI), dpi=DPI)
  page.figimage(np.asarray(im), origin='upper')
  page.savefig(name + '.pdf', dpi=DPI, metadata={'CreationDate': None})
  plt.close(page)
  return show(name + '.png')


def show(path, width=1400):
  '''A reduced copy of a saved PNG for display in a notebook.'''
  from IPython.display import Image as Shown

  im = Image.open(path).convert('RGBA')
  bg = Image.new('RGBA', im.size, 'white')
  im = Image.alpha_composite(bg, im).convert('RGB')
  if im.width > width:
    im = im.resize((width, round(im.height * width / im.width)), Image.LANCZOS)
  buf = io.BytesIO()
  im.save(buf, format='PNG')
  return Shown(data=buf.getvalue())
