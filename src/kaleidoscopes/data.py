'''Paths of the figure and number folders, and the reading and writing of panel data.

A panel folder holds data.json for numbers and short lists, and data.npz for states of many individuals.
'''

import json
from pathlib import Path

import numpy as np

SRC = Path(__file__).resolve().parents[1]
FIGS = SRC / 'figs'
NUMBERS = SRC / 'numbers'


def panel(fig, name):
  '''The folder of panel name of figure fig, for example panel('fig1', 'a'), created when missing.'''
  d = FIGS / fig / name
  d.mkdir(parents=True, exist_ok=True)
  return d


def write_json(path, obj):
  '''Write obj as indented JSON, with a newline at the end.'''
  Path(path).write_text(json.dumps(obj, indent=1) + '\n')


def read_json(path):
  return json.loads(Path(path).read_text())


def write_npz(path, **arrays):
  '''Write compressed arrays. A boolean array is stored as one byte per entry before compression.'''
  np.savez_compressed(path, **arrays)


def read_npz(path):
  with np.load(path) as z:
    return {k: z[k] for k in z.files}
