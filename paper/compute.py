# Standard Library
from fractions import Fraction
from itertools import product

# First Party
from ouropen_emit import Emitter


def terminals(a, b, c):
    balance = a + 1
    holding = 2 * balance / 3
    last = balance + holding * (b - 1) + 1
    shift = a / 6
    changed = last - shift * (b - 1)
    assert 0 <= holding - shift <= balance
    assert 0 <= last / 3 + shift <= changed
    return last + last / 3 * (c - 1), changed + (last / 3 + shift) * (c - 1)


def mean(values):
    return sum(values) / len(values)


def variance(values):
    center = mean(values)
    return mean([(x - center)**2 for x in values])


out = Emitter()
law = (Fraction(1, 2), Fraction(2))
old, new = zip(*(terminals(*path) for path in product(law, repeat=3)))
out.check('same mean', mean(old) == mean(new))
gain = variance(old) - variance(new)
out.check('swap identity', gain == variance(law) * mean(
    [r * r for r in law]) / (2 * 3**2))
out.emit('saving', str(gain))
out.save()
