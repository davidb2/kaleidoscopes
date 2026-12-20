'''Endpoints of intervals of the benefit b written as decimals, in exact rational arithmetic.

An endpoint is exact when the decimal terminates after at most 4 digits, or when the decimal repeats with at
most 6 repeating digits. An overline is placed over the repeating digits, for example 5/3 = 1.\\overline{6}. Every other
endpoint is rounded inward, a lower endpoint up and an upper endpoint down.
'''

from fractions import Fraction


def _order10(r):
  '''Multiplicative order of 10 modulo r, for r > 1 without the factors 2 and 5.'''
  k, v = 1, 10 % r
  while v != 1:
    v = v * 10 % r
    k += 1
  return k


def dec_parts(x, side, digits=4, max_period=6):
  '''The TeX string of the endpoint x and the value of the string as a Fraction.

  side is 'lo' for a lower endpoint and 'hi' for an upper endpoint.
  '''
  x = Fraction(x)
  p, q = x.numerator, x.denominator
  assert p >= 0
  r, e2, e5 = q, 0, 0
  while r % 2 == 0:
    r //= 2
    e2 += 1
  while r % 5 == 0:
    r //= 5
    e5 += 1
  pre = max(e2, e5)
  if r > 1 and pre <= digits and _order10(r) <= max_period:
    whole, rem = divmod(p, q)
    ds = []
    for _ in range(pre + _order10(r)):
      rem *= 10
      ds.append(str(rem // q))
      rem %= q
    return f'{whole}.{"".join(ds[:pre])}\\overline{{{"".join(ds[pre:])}}}', x
  s = x * 10**digits
  up = s.denominator != 1 and side == 'lo'
  n = -(-s.numerator // s.denominator) if up else s.numerator // s.denominator
  return f'{n // 10**digits}.{n % 10**digits:0{digits}d}'.rstrip('0').rstrip('.'), Fraction(n, 10**digits)


def dec_tex(x, side, digits=4):
  '''The TeX string of dec_parts.'''
  return dec_parts(x, side, digits)[0]


def dec_interval(lo, hi):
  '''The two endpoints of the interval lo < b < hi as TeX strings, and the number of digits of a rounded endpoint.

  A rounded endpoint has 4 digits, or more digits when the interval is narrower than 0.0001.
  '''
  for digits in range(4, 10):
    (a, va), (c, vc) = dec_parts(lo, 'lo', digits), dec_parts(hi, 'hi', digits)
    if va < vc:
      assert Fraction(lo) <= va < vc <= Fraction(hi)
      return a, c, digits
  raise ValueError((lo, hi))
