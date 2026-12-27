"""Finite checks for overlap_ward_numbers_dec26.md.

Sources and fields are plane waves with nilpotent marks, in two-component form. The
rational tables give the action of a supercurrent on the sources, and the quadratic
actions of free multiplets in these sources. The program compares the first table with
the merged contacts, tests the invariance of the actions, and solves the consistency
condition for the numbers of weight two.
No estimate of the packets, no limit and no loop integral is tested.
"""
import importlib.util
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path

import numpy as np

RNG = np.random.default_rng(20261226)
COUNT = [0]
E2 = np.array([[0, 1], [-1, 0]], complex)
# numbers of undotted and dotted indices; J, K, T, e, E are the sources of the two currents,
# of the tensor, and the two parameters; u, U is a second pair of parameters, x a translation
KIND = dict(J=(2, 1), K=(1, 2), R=(1, 1), f=(0, 0), g=(0, 0), T=(2, 2), e=(1, 0), E=(0, 1),
            u=(1, 0), U=(0, 1), x=(1, 1), p=(0, 0), q=(0, 0), F=(0, 0), G=(0, 0), c=(1, 0),
            C=(0, 1), A=(1, 1), l=(1, 0), L=(0, 1), D=(0, 0), a=(2, 0), b=(0, 2), w=(0, 0))
ODD = set('JKeEuUcClL')
WEIGHT = dict(J=.5, K=.5, R=1, f=1, g=1, T=0, e=-.5, E=-.5, u=-.5, U=-.5, x=-1)
CHARGE = dict(J=-1, K=1, R=0, f=2, g=-2, T=0, e=-1, E=1, u=-1, U=1, x=0)
MATTER = 'pqFGcCAlLD'

# X<fields|contraction:coefficient ... ; d is a derivative, contractions as in Word
SOURCE = """J<de|0:-1 1:-1; J<e R|0:2/3 1:1; J<e J K|0:5/6 1:7/12 2:1/2 3:3/4 4:1/2 5:7/12 6:1 7:3/4 8:1/2 9:1/4;
J<E g|0:-1; J<E J J|0:-5/12 2:-5/4 4:1/6; K<e f|0:1; K<e K K|0:-5/12 1:-5/4 2:1/6; K<dE|0:-1 1:-1;
K<E R|0:-2/3 1:-1; K<E J K|0:-7/12 1:-1/4 2:-1/2 3:-1/2 5:1/6 6:1/2 7:-1/3 9:1/2; R<e dK|0:3/4 2:1/4 3:-1/4;
R<de K|1:1/4 2:1/4 3:1/4; R<e J f|0:-1 1:-1/2; R<e K R|0:1/6 1:-2/3 2:1/6 3:-1/6;
R<e J K K|0:1/3 1:1/6 2:1/12 3:-1/6 4:5/6 10:1/4 11:1/4 12:1/3 13:1/4 14:2/3; R<E dJ|0:-3/4 1:-1/4 3:1/4;
R<dE J|1:-1/4 2:-1/4 3:-1/4; R<E J R|0:1/6 1:1/6 2:-2/3 3:-1/6; R<E K g|0:-1 1:-1/2;
R<E J J K|0:1/12 5:1/12 6:1/6 7:1/4 8:1/6 9:1/12 10:-5/6 11:-3/4 15:-1/3 16:-1/12 19:-1/3;
f<E dK|0:-2/3 1:-1/3; f<dE K|0:1/3 1:-1/3; g<e dJ|0:2/3 1:1/3; g<de J|0:-1/3 1:1/3; T<e K|1:-1 2:-1 3:-2;
T<E J|1:-1 2:-1 3:-2"""
MOVE = """R<dx R|0:1/4 1:-1/4 2:-1/4; R<x dR|0:1/2; f<dx f|0:1/2; f<x df|0:1/2; g<dx g|0:1/2; g<x dg|0:1/2;
T<dx|0:1/2 1:1/2 2:1/2 3:1"""
ETA = """e<e U J|0:1/2 1:-1/4; e<e u K|0:1/4 1:1/2; E<E U J|0:1/4 1:1/2; E<e U K|0:1/2 1:-1/4; x<e U|0:-2"""
D_VECTOR = """A<e L|0:1; A<E l|0:1; l<e D|0:1; l<e a|0:-1; L<E D|0:-1; L<E b|0:-1; D<e dL|0:1/2; D<E dl|0:-1/2;
l<e J L|0:1 1:1/2; l<E J l|0:-1/2 1:1/2; L<e K L|0:-1/2 1:1/2; L<E K l|0:1 1:1/2; D<e K b|1:-1/2;
D<e R L|0:1/2; D<E J a|1:1/2; D<E R l|0:1/2; D<e J K L|1:-1/4 2:1/4; D<e K K l|0:1/4 1:1/2;
D<E J J L|0:-1/4 2:-1/2; D<E J K l|1:1/4 2:-1/4"""
D_CHIRAL = """p<e c|0:1; c<e F|0:1; c<E dp|0:1; F<E dc|0:-1; q<E C|0:1; C<E G|0:1; C<e dq|0:1; G<e dC|0:-1;
c<e K c|0:-1/2 1:-1/2; c<E J c|1:-1/2; F<e f c|0:-1; F<E J F|0:-1; F<E K dp|0:-1; F<E R c|0:-1/3;
C<e K C|1:-1/2; C<E J C|0:-1/2 1:-1/2; G<e J dq|0:-1; G<e K G|0:-1; G<e R C|0:1/3; G<E g C|0:1;
F<e K K c|0:-7/18; F<E J K c|1:-7/18 2:-1/18 3:-4/9; G<E J J C|0:-7/18; G<e J K C|2:7/18 1:1/18 0:4/9"""
D_MASS = """c<E A|0:1; F<E L|0:-1; C<e A|0:-1; G<e l|0:1; F<E K A|0:-1; G<e J A|0:1"""
VECTOR = """dl L|0:1; D D|0:1; a a|1:1/2; J L a|1:-1; K l b|1:-1; R l L|0:-1; T dl L|0:-1/4 3:-1/2; dT l L|0:-1/4 1:1/4;
T a b|3:1/2; J J L L|0:-1/8 2:-1/4; J K l L|0:-1/2 3:1/2; K K l l|0:-1/8 1:-1/4; T J L a|2:5/8;
T J L b|9:-1/2; T K l a|9:-1/2; T K l b|1:5/8; T R l L|0:3/4; T J J L L|0:5/32 5:5/16;
T J K l L|0:5/8 6:-5/8; T K K l l|0:5/32 1:5/16"""
CHIRAL = """ddp q|0:1; dc C|0:2; F G|0:-2; J dc q|1:-2; dJ c q|0:-4/3 1:-2/3; K dp C|1:2; dK p C|0:2/3 1:4/3;
R dp q|0:-4/3; dR p q|0:-2/3; R c C|0:2/3; f p G|0:-2; g F q|0:2; T ddp q|0:1/2 3:-1; ddT p q|0:1/6 3:-1/6;
dT dp q|0:-1 1:-1; T dc C|0:1/2 3:-1; dT c C|0:-1/2 1:-1/2; T F G|0:-1; J J F q|0:1/3 1:-1/3;
J K dp q|1:-2/3 2:-2/3 3:-2/3; J dK p q|0:1/3 1:1/3 2:-1/3 3:2/3; dJ K p q|0:-1/3 2:-1/3 3:-1/3;
J K c C|0:1 1:1/3 2:4/3 3:1/3; J R c q|0:2/3 1:2/3; K K p G|0:1/3 1:-1/3; K R p C|0:-2/3 1:-2/3;
R R p q|0:4/9; f g p q|0:2; T J dc q|0:-1/2 2:1/4 5:1 7:1 9:1; T dJ c q|0:1/6 2:1/12 5:2/3 7:1/3;
dT J c q|0:5/6 1:-1/2 2:2/3 3:1/6 8:1/3; T J F C|0:1/6 3:-2/9; T K dp C|0:1/2 1:-1/4 7:-1 8:-1 9:-1;
T dK p C|0:-1/12 1:-1/6 7:-1/3 8:-2/3; dT K p C|0:-1/6 1:-1/3 3:2/3 4:1/3; T K c G|0:1/6 3:-2/9;
T R dp q|3:2/3; T dR p q|3:1/3; dT R p q|0:1/3; T R c C|0:-1/6; J J K c q|3:1/3 4:1/6;
J J f p q|0:1/3 1:-1/3; J K K p C|0:-1/3 6:1/3; J K R p q|1:-2/9 2:-2/9 3:-2/9; K K g p q|0:-1/3 1:1/3;
T J J F q|0:-1/6 2:1/6; T J K dp q|1:1/3 5:1/3 6:1/3 18:1/3 19:1/3 23:1/3;
T J dK p q|0:-7/12 1:-1/3 6:-1/2 12:1/2 13:1/3 14:1/3 17:1/2 18:1/3 19:1/3 22:1/2 23:1/6 24:1/6;
T dJ K p q|0:1/6 5:1/6 6:1/6 12:1/6 17:1/6 18:1/6;
dT J K p q|0:2/3 1:1/2 2:-2/3 4:1/3 5:1/3 6:1/6 7:-2/3 8:-1/3 20:1/3 21:1/3;
T J K c C|0:-3/4 1:-1/4 5:-1 6:-1/4; T J R c q|0:-5/12 2:-5/12; T J f p C|0:1/6 3:-2/9;
T K K p G|0:-1/6 1:1/6; T K R p C|0:5/12 1:5/12; T K g c q|0:-1/6 3:2/9; T R R p q|0:-2/9; T f g p q|0:-1;
J J K K p q|0:-1/9 1:1/18 7:2/9 8:-1/9 11:-2/9 17:1/9 18:2/9;
T J J K c q|0:-5/108 6:-73/216 10:-77/432 16:1/27 28:-2/27 33:-4/27 34:-2/27 38:-2/27 48:-4/27 54:2/27 63:-4/27;
T J J f p q|0:-1/3 2:1/3; T J K K p C|0:23/72 1:-1/18 3:-1/18 15:-3/8 33:2/27 34:2/27 37:2/27;
T J K R p q|1:2/9 5:2/9 6:2/9; T K K g p q|0:1/3 1:-1/3;
T J J K K p q|1:-1/12 16:-1/3 17:1/6 29:1/3 44:-1/6 45:-1/3; dJ p c|0:2/3 1:4/3; R dp p|0:-2/3; g c c|0:1;
g p F|0:2; ddT p p|0:1/12 3:-1/12; J J c c|0:1/6 2:-1/6; J J p F|0:1/3 1:-1/3;
J K dp p|0:1/3 1:-1/3 2:-2/3 3:-1/3; J dK p p|0:1/3 1:1/3 3:1/3; J R p c|0:2/3 1:2/3; R R p p|0:2/9;
f g p p|0:1; T dJ p c|0:-1/12 2:-1/6 5:-1/3 7:-2/3; dT J p c|0:-1/6 2:-1/3 3:2/3 8:1/3; T R dp p|3:1/3;
T g c c|0:-1/4; J J K p c|3:1/3 4:1/6; J J f p p|0:1/6 1:-1/6; J K R p p|1:-1/9 2:-1/9 3:-1/9;
K K g p p|0:-1/6 1:1/6; T J J c c|0:-1/8 4:1/8; T J J p F|0:-1/6 2:1/6;
T J K dp p|0:-1/6 5:1/3 13:-1/3 14:-1/3 17:-1/3 18:-1/3 19:-1/6 24:-1/6;
T J dK p p|0:-1/4 1:-5/24 5:-1/24 6:-1/8 12:1/4 13:1/4 14:1/12 17:1/12 18:1/12 19:-1/12 22:1/12;
T dJ K p p|0:-1/4 1:-1/6 5:-1/6 6:-1/12 12:1/12 13:1/12 14:1/6 17:1/12 18:1/6 22:1/6 23:1/6;
T J R p c|0:-5/12 2:-5/12; T K g p c|0:-1/6 3:2/9; T R R p p|0:-1/9; T f g p p|0:-1/2;
J J K K p p|0:-1/18 1:1/36 7:1/9 8:-1/18 11:-1/9 17:1/18 18:1/9;
T J J K p c|0:-5/108 6:-73/216 10:-77/432 16:1/27 28:-2/27 33:-4/27 34:-2/27 38:-2/27 48:-4/27 54:2/27 63:-4/27;
T J J f p p|0:-1/6 2:1/6; T J K R p p|1:1/9 5:1/9 6:1/9; T K K g p p|0:1/6 1:-1/6;
T J J K K p p|1:-1/24 16:-1/6 17:1/12 29:1/6 44:-1/12 45:-1/6; dK q C|0:2/3 1:4/3; R dq q|0:2/3; f C C|0:-1;
f q G|0:-2; ddT q q|0:1/12 3:-1/12; J K dq q|0:1/3 1:1/3 3:1/3; J dK q q|0:1/3 1:1/3 3:1/3;
K K C C|0:1/6 2:-1/6; K K q G|0:1/3 1:-1/3; K R q C|0:-2/3 1:-2/3; R R q q|0:2/9; f g q q|0:1;
T dK q C|0:-1/12 1:-1/6 7:-1/3 8:-2/3; dT K q C|0:-1/6 1:-1/3 3:2/3 4:1/3; T R dq q|3:-1/3; T f C C|0:1/4;
J J f q q|0:1/6 1:-1/6; J K K q C|0:-1/3 6:1/3; J K R q q|1:-1/9 2:-1/9 3:-1/9; K K g q q|0:-1/6 1:1/6;
T J K dq q|0:-1/6 1:-1/3 6:-1/3 13:-1/3 14:-1/3 17:-1/3 18:-2/3 19:-1/2 23:-1/3 24:-1/6;
T J dK q q|0:-1/4 1:-5/24 5:-1/24 6:-1/8 12:1/4 13:1/4 14:1/12 17:1/12 18:1/12 19:-1/12 22:1/12;
T dJ K q q|0:-1/4 1:-1/6 5:-1/6 6:-1/12 12:1/12 13:1/12 14:1/6 17:1/12 18:1/6 22:1/6 23:1/6;
T J f q C|0:1/6 3:-2/9; T K K C C|0:-1/8 2:1/8; T K K q G|0:-1/6 1:1/6; T K R q C|0:5/12 1:5/12;
T R R q q|0:-1/9; T f g q q|0:-1/2; J J K K q q|0:-1/18 1:1/36 7:1/9 8:-1/18 11:-1/9 17:1/18 18:1/9;
T J J f q q|0:-1/6 2:1/6; T J K K q C|0:23/72 1:-1/18 3:-1/18 15:-3/8 33:2/27 34:2/27 37:2/27;
T J K R q q|1:1/9 5:1/9 6:1/9; T K K g q q|0:1/6 1:-1/6;
T J J K K q q|1:-1/24 16:-1/6 17:1/12 29:1/6 44:-1/12 45:-1/6"""
MASS = """p F|0:1; c c|0:1/2; K p c|0:1; f p p|0:3/2; T p F|0:1/2; T c c|0:1/8; T K p c|0:-5/24 3:1/9"""
MASSBAR = """q G|0:1; C C|0:1/2; J q C|0:1; g q q|0:-3/2; T q G|0:1/2; T C C|0:1/8; T J q C|0:-5/24 3:1/9"""
FIRST = """dA p|0:-1; dA q|0:1; l c|0:-2; L C|0:2; D p|0:-2; D q|0:-2; J A c|1:-2; J L p|0:1; J L q|0:1; K A C|1:2;
K l p|0:-1; K l q|0:-1; R A p|0:-4/3; R A q|0:-4/3; T dA p|0:-1/2 3:1; dT A p|0:1 1:1; T dA q|0:1/2 3:-1;
dT A q|0:-1 1:-1; T D p|0:-1/2; T D q|0:-1/2; J K A p|1:-2/3 2:-2/3 3:-2/3; J K A q|1:-2/3 2:-2/3 3:-2/3;
T J A c|0:-1/2 2:1/4 5:1 7:1 9:1; T J L p|0:-3/8; T J L q|0:-3/8; T K A C|0:1/2 1:-1/4 7:-1 8:-1 9:-1;
T K l p|0:3/8; T K l q|0:3/8; T R A p|3:2/3; T R A q|3:2/3; T J K A p|1:1/3 5:1/3 6:1/3 18:1/3 19:1/3 23:1/3;
T J K A q|1:1/3 5:1/3 6:1/3 18:1/3 19:1/3 23:1/3"""
SECOND = """A A|0:1; T A A|0:1/2 3:-1"""


def check(value, text):
    COUNT[0] += 1
    assert value, text


def gauss(*shape):
    return RNG.normal(size=shape) + 1j * RNG.normal(size=shape)


# ---- plane waves ----------------------------------------------------------------------

class Frame:
    """n samples; each mark has a parity and a momentum (n, 2, 2). Bits label marks."""

    def __init__(self, names, n, closed=True, fixed=None):
        self.odd = [m in ODD for m in names]
        self.n, self.size = n, len(names)
        self.full = (1 << self.size) - 1
        mom = fixed if fixed is not None else gauss(self.size, n, 2, 2)
        if closed and fixed is None:
            mom[-1] = -mom[:-1].sum(0)
        self.mom, self._p, self._s = mom, {}, {}

    def p(self, marks):
        if marks not in self._p:
            self._p[marks] = sum(self.mom[i] for i in range(self.size) if marks >> i & 1)
        return self._p[marks]

    def sign(self, a, b):
        if (a, b) not in self._s:
            odd = [i for i in range(self.size) if self.odd[i]]
            swaps = sum(1 for j in odd if b >> j & 1 for i in odd if i > j and a >> i & 1)
            self._s[a, b] = -1 if swaps % 2 else 1
        return self._s[a, b]


def kron(x, y):
    n, a, b = x.shape
    _, c, d = y.shape
    return np.einsum('nab,ncd->nacbd', x, y).reshape(n, a * c, b * d)


def total(*configs):
    """Sum of configurations {name: {marks: (n, 2^undotted, 2^dotted)}}."""
    out = {}
    for config in configs:
        for name, field in config.items():
            new = dict(out.get(name, {}))
            for marks, t in field.items():
                new[marks] = new[marks] + t if marks in new else t
            out[name] = new
    return out


@lru_cache(None)
def matchings(k):
    if k == 0:
        return ((),)
    return tuple(((0, i),) + tuple((x + 1, y + 1) for x, y in a) + tuple((x + i + 1, y + i + 1) for x, y in b)
                 for i in range(1, k, 2) for a in matchings(i - 1) for b in matchings(k - i - 1))


@lru_cache(None)
def invariants(k):
    """The planar contractions of k indices, a basis of the invariants."""
    rows = []
    for m in matchings(k):
        t = np.ones((), complex)
        for _ in m:
            t = np.multiply.outer(t, E2)
        rows.append(np.transpose(t, np.argsort([i for pair in m for i in pair])).ravel())
    return np.array(rows).reshape(-1, 2 ** k)


class Word:
    """A product of fields, 'ddp q'. A contraction is a pair of planar matchings."""

    def __init__(self, text):
        self.text = text
        self.fields = tuple((w[-1], len(w) - 1) for w in text.split())
        self.names = tuple(sorted(f for f, _ in self.fields))
        self.up = sum(KIND[f][0] + k for f, k in self.fields)
        self.down = sum(KIND[f][1] + k for f, k in self.fields)
        even = self.up % 2 == 0 and self.down % 2 == 0
        self.size = len(matchings(self.up)) * len(matchings(self.down)) if even else 0

    def multiply(self, frame, config, target, cache, close=True):
        now = {0: np.ones((frame.n, 1, 1), complex)}
        for i, (name, k) in enumerate(self.fields):
            if (name, k) not in cache:
                g = config.get(name, {})
                for _ in range(k):
                    g = {m: kron(frame.p(m), t) for m, t in g.items()}
                cache[name, k] = g
            new, last = {}, close and i == len(self.fields) - 1
            for m, x in now.items():
                for m2, y in cache[name, k].items():
                    both = m | m2
                    if m & m2 or both & ~target or last and both != target:
                        continue
                    v = frame.sign(m, m2) * kron(x, y)
                    new[both] = new[both] + v if both in new else v
            now = new
            if not now:
                break
        return now

    def values(self, frame, config, target, cache):
        """(n, size): all contractions, the coefficient of the marks in target."""
        t = self.multiply(frame, config, target, cache).get(target)
        if t is None:
            return np.zeros((frame.n, self.size), complex)
        return np.einsum('iu,nuv,jv->nij', invariants(self.up), t, invariants(self.down),
                         optimize=True).reshape(frame.n, -1)


def rows(table):
    for item in table.replace('\n', ' ').split(';'):
        head, tail = item.strip().split('|')
        yield head, {int(k): float(Fraction(v)) for k, v in (z.split(':') for z in tail.split())}


class Action:
    def __init__(self, table):
        self.items = []
        for head, numbers in rows(table):
            word = Word(head)
            c = np.zeros(word.size)
            c[list(numbers)] = list(numbers.values())
            c = c.reshape(len(matchings(word.up)), -1)
            self.items.append((word, np.einsum('iu,ij,jv->uv', invariants(word.up), c, invariants(word.down))))

    def __call__(self, frame, config, target=None):
        """The value and the sum of the absolute values of its terms."""
        target = frame.full if target is None else target
        cache, out, size = {}, np.zeros(frame.n, complex), np.zeros(frame.n)
        for word, c in self.items:
            t = word.multiply(frame, config, target, cache).get(target)
            if t is not None:
                v = np.einsum('uv,nuv->n', c, t)
                out, size = out + v, size + abs(v)
        return out, size


class Rule:
    """A transformation: the variation of each field as a sum of contracted products."""

    def __init__(self, table):
        self.items = []
        for head, numbers in rows(table):
            name, text = head.split('<')
            word, (u, d) = Word(text), KIND[name]
            iu, iv = invariants(word.up + u), invariants(word.down + d)
            c = np.zeros((len(iu), len(iv)))
            for k, v in numbers.items():
                c[divmod(k, len(iv))] = v
            iu, iv = iu.reshape(len(iu), 2 ** word.up, 2 ** u), iv.reshape(len(iv), 2 ** word.down, 2 ** d)
            low = [np.eye(1), E2, np.kron(E2, E2)]
            self.items.append((name, word, np.einsum('ij,iux,xa,jvy,yb->uvab', c, iu, low[u], iv, low[d],
                                                     optimize=True)))

    def __call__(self, frame, config):
        cache, out = {}, {}
        for name, word, c in self.items:
            for marks, t in word.multiply(frame, config, frame.full, cache, close=False).items():
                v = np.einsum('uvab,nuv->nab', c, t, optimize=True)
                field = out.setdefault(name, {})
                field[marks] = field[marks] + v if marks in field else v
        return out


def with_curl(frame, config):
    """Add the two field strengths a, b of the vector field A."""
    if 'A' not in config:
        return config
    a, b = {}, {}
    for marks, t in config['A'].items():
        p = frame.p(marks)
        x, y = np.einsum('nax,nby,xy->nab', p, t, E2), np.einsum('nxa,nyb,xy->nab', p, t, E2)
        a[marks] = (x + x.swapaxes(1, 2)).reshape(-1, 4, 1) / 2
        b[marks] = (y + y.swapaxes(1, 2)).reshape(-1, 1, 4) / 2
    return {**config, 'a': a, 'b': b}


def wave(name, n):
    u, d = KIND[name]
    t = gauss(n, 2 ** u, 2 ** d)
    if name == 'T':                                    # a symmetric tensor
        s = t.reshape(n, 2, 2, 2, 2)
        t = ((s + s.transpose(0, 2, 1, 4, 3)) / 2).reshape(n, 4, 4)
    return t


def fill(names, n, start=0):
    """One mark for each entry of names; an entry is a string of fields of one parity."""
    out = {}
    for i, entry in enumerate(names):
        for name in entry:
            out.setdefault(name, {})[1 << (start + i)] = wave(name, n)
    return out


S, MOVED, CLOSE = Rule(SOURCE), Rule(MOVE), Rule(ETA)
DV, DC, DM = Rule(D_VECTOR), Rule(D_CHIRAL), Rule(D_MASS)


# ---- 1. the table of the source operator ----------------------------------------------

def check_operator():
    file = Path(__file__).with_name('check_overlap_current_contacts_dec26.py')
    spec = importlib.util.spec_from_file_location('contacts', file)
    old = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    vec, low = old.VEC, old.EPS

    def spinor(name, t):
        if name in 'JK':
            return np.einsum('mb,mac,be->aec' if name == 'J' else 'mb,mac,be->ace', t, vec,
                             low['JK'.index(name)]).reshape((4, 2) if name == 'J' else (2, 4))
        if name == 'R':
            return np.einsum('m,mac->ac', t, vec)
        if name == 'T':
            return np.einsum('mn,mac,nbd->abcd', t, vec, vec).reshape(4, 4)
        return np.array(t).reshape(1, 1)

    def compare(side, eps, momenta, labels, value, text):
        frame = Frame(['eE'[side]] + [k for k, _ in labels], 1, closed=False,
                      fixed=np.array([[np.einsum('m,mac->ac', p, vec)] for p in momenta]))
        shape = (1, 2, 1) if side == 0 else (1, 1, 2)
        config = {'eE'[side]: {1: (eps @ low[side]).reshape(shape)}}
        for i, (k, t) in enumerate(labels):
            config.setdefault(k, {})[2 << i] = spinor(k, t)[None]
        mine = S(frame, config)
        bits = old.top(0, *[i + 1 for i, (k, _) in enumerate(labels) if k in 'JK'])
        for name in 'JKRfgT':
            a = mine.get(name, {}).get(frame.full, np.zeros((1, 1)))
            b = -spinor(name, value[name][..., bits])
            check(abs(a - b).max() < 1e-9 * (1 + abs(b).max()), text + name)

    shapes = dict(J=(4, 2), K=(4, 2), R=(4,), f=(), g=())

    def label(name, bit):
        t = gauss(*shapes[name]) if shapes[name] else np.array(gauss())
        return t, old.Label(**{name: old.lift(t, bit if name in 'JK' else None)})
    for side in (0, 1):
        eps = gauss(2)
        p, k, l, m = gauss(4, 4)
        lifted = old.lift(eps, 0)
        for one in 'JKRfg':
            t, a = label(one, 1)
            compare(side, eps, (p, k), [(one, t)], old.one(side, lifted, p, a, k), 'one label ')
            for two in 'JKRfg'['JKRfg'.index(one):]:
                t2, b = label(two, 2)
                compare(side, eps, (p, k, l), [(one, t), (two, t2)],
                        old.two(side, lifted, p, a, k, b, l), 'two labels ')
        own, other = 'JK'[side], 'KJ'[side]
        (t, _), (t2, b), (t3, c) = label(own, 1), label(other, 2), label(other, 3)
        compare(side, eps, (p, k, l, m), [(own, t), (other, t2), (other, t3)],
                old.third(side, lifted, side, old.lift(t, 1), b, c), 'three labels ')
    # two variations of one label close on a translation and on the parameters eta
    for one in 'JKRfg':
        for first, second in ('eu', 'eU', 'EU'):
            frame = Frame([first, second, one], 3, closed=False)
            waves = fill([first, second, one], 3)
            src = {k: v for k, v in waves.items() if k in shapes}
            e1, e2 = {first: waves[first]}, {second.replace('u', 'e').replace('U', 'E'): waves[second]}
            d1, d2 = S(frame, {**src, **e1}), S(frame, {**src, **e2})
            left = total(S(frame, {**total(src, d1), **e2}), {k: {m: -v for m, v in f.items()}
                         for k, f in S(frame, {**total(src, d2), **e1}).items()})
            new = CLOSE(frame, waves)
            right = total(S(frame, {**src, **{k: v for k, v in new.items() if k in 'eE'}}),
                          {k: {m: -v for m, v in f.items()} for k, f in
                           MOVED(frame, {**src, 'x': new.get('x', {})}).items()})
            for name in 'Rfg':                         # J and K need contacts of T, not in the table
                zero = np.zeros((3, 1, 1))
                a, b = (z.get(name, {}).get(frame.full, zero) for z in (left, right))
                check(abs(a - b).max() < 1e-8, 'closure ' + one + name)


# ---- 2. invariant actions ---------------------------------------------------------------

def backgrounds(limit):
    """Parities of the marks of the sources, up to a total weight."""
    for n in range(6):
        for odd in range(n + 1):
            if odd / 2 + n - odd <= limit:
                yield ['JK'] * odd + ['Rfg'] * (n - odd)


def vanishes(parts, frame, text, tol=1e-10):
    """The sum of actions, each at its own configuration, is zero."""
    values = [action(frame, with_curl(frame, config)) for action, config in parts]
    value, size = sum(v for v, _ in values), sum(s for _, s in values)
    if size.max() < 1e-12:
        return 0
    check((abs(value) <= tol * size).all(), text)
    return 1


def check_invariance():
    vector, chiral = Action(VECTOR), Action(CHIRAL)
    mass, massbar = Action(MASS), Action(MASSBAR)
    first, second = Action(FIRST), Action(SECOND)
    boson, fermion = 'pqFGAD', 'cClL'
    seen = dict.fromkeys(['vector', 'chiral', 'mass', 'massbar', 'first', 'second'], 0)
    for limit, cases in ((2.5, ('vector', 'chiral')), (1.5, ('mass', 'massbar', 'first')), (.5, ('second',))):
        for sources in backgrounds(limit):
            for pair in ((boson, boson), (fermion, fermion), (boson, fermion), (fermion, boson)):
                names = ['eE'] + sources + list(pair)
                if sum(z[0] in ODD for z in names) % 2:
                    continue
                n = 3
                frame = Frame([z[0] for z in names], n)
                waves = fill(names, n)
                moved = total(waves, {k: v for k, v in S(frame, waves).items()})
                full = with_curl(frame, waves)
                massless = total(moved, DV(frame, full), DC(frame, full))
                heavy = total(waves, DM(frame, full))
                for case in cases:
                    parts = {'vector': [(vector, massless)], 'chiral': [(chiral, massless)],
                             'mass': [(mass, massless)], 'massbar': [(massbar, massless)],
                             'first': [(first, massless), (chiral, heavy)],
                             'second': [(second, massless), (first, heavy)]}[case]
                    seen[case] += vanishes(parts, frame, 'invariance ' + case)
    check(min(seen.values()) >= 2, 'an empty test')
    # local gauge invariance A -> A - dw, p -> p + m w, q -> q - m w, with one tensor
    for limit, order in ((2.5, 1), (.5, 2)):
        for sources in backgrounds(limit):
            for tensor in ([], ['T']):
                for slot in (boson, fermion):
                    names = ['w'] + sources + tensor + [slot]
                    if sum(z[0] in ODD for z in names) % 2:
                        continue
                    frame = Frame([z[0] for z in names], 2)
                    waves = fill(names, 2)
                    w = waves.pop('w')[1]
                    a = {'A': {1: -frame.p(1) * w}}
                    s = {'p': {1: w}, 'q': {1: -w}}
                    parts = ([(vector, total(waves, a))], [(first, total(waves, a)), (chiral, total(waves, s))],
                             [(second, total(waves, a)), (first, total(waves, s))])
                    for part in parts[order - 1:order + 1]:
                        vanishes(part, frame, 'gauge invariance')
    # the transformations do not see the gauge directions
    for sources in backgrounds(1.5):
        frame = Frame(['e', 'w'] + [z[0] for z in sources], 2, closed=False)
        waves = fill(['eE', 'w'] + sources, 2)
        w = waves.pop('w')[2]
        a = with_curl(frame, total(waves, {'A': {2: -frame.p(2) * w}}))
        s = total(waves, {'p': {2: w}, 'q': {2: -w}})
        out = total(DM(frame, a), DC(frame, s), {'A' + k: v for k, v in DV(frame, a).items()})
        for field in out.values():
            for marks, t in field.items():
                check(marks != frame.full or abs(t).max() < 1e-9, 'gauge directions')
    # fields only in terms with one or two currents, or with R
    for word, _ in vector.items:
        check(not set(word.names) & set('fg') and sum(k in 'JKR' for k in word.names) <= 2, 'vertices')
    return vector, chiral, mass, massbar, first, second


def check_propagators(actions):
    """With a gauge term all masses are equal, so all graphs are analytic at zero momentum."""
    vector, chiral, mass, massbar, first, second = actions
    bosons, fermions = 'ADpqFG', 'lLcC'

    def form(action, k, names):
        slots = [(z, i) for z in names for i in range(2 ** sum(KIND[z]))]
        pairs = list(product(range(len(slots)), repeat=2))
        n = len(pairs)
        moment = np.stack([np.repeat(k[None], n, 0), np.repeat(-k[None], n, 0)])
        frame = Frame([names[-1]] * 2, n, fixed=moment)
        config = {z: {1 << m: np.zeros((n, 2 ** KIND[z][0], 2 ** KIND[z][1]), complex) for m in (0, 1)}
                  for z in names}
        for row, pair in enumerate(pairs):
            for m, slot in enumerate(pair):
                config[slots[slot][0]][1 << m][row].flat[slots[slot][1]] = 1
        value = action(frame, with_curl(frame, config))[0]
        return value.reshape(len(slots), -1)

    def gauge(k, m, root):
        """d.A and p - q in one linear form, for the coefficient root^2 of the vector action."""
        frame = Frame(['A'], 4, fixed=np.repeat(k[None, None], 4, 1))
        value = Word('dA').values(frame, {'A': {1: np.eye(4, dtype=complex).reshape(4, 2, 2)}}, 1, {})[:, 0]
        return np.concatenate([value * root / 2, [0], [m / root, -m / root], [0, 0]])
    ratio, single = [], []
    root = 1.3                                         # the vector action has the factor root^2
    for _ in range(4):
        k, m = gauss(2, 2), gauss()
        square = np.linalg.det(k)
        parts = [root ** 2 * form(vector, k, names) + form(chiral, k, names) + m * form(first, k, names)
                 + m * m * form(second, k, names) for names in (bosons, fermions)]
        parts[0] = parts[0] + 2 * np.outer(gauge(k, m, root), gauge(-k, m, root))
        heavy = [form(chiral, k, z) + m * (form(mass, k, z) + form(massbar, k, z)) for z in ('pqFG', 'cC')]
        pole = square - 2 * m * m / root ** 2
        ghost = gauge(k, m, root) @ np.concatenate([-k.ravel(), [0, m, -m, 0, 0]])
        ratio.append([ghost / pole] + [np.linalg.det(z) / pole ** n for z, n in zip(parts, (6, 4))])
        single.append([np.linalg.det(z) / (square + m * m / 4) ** 2 for z in heavy])
    for values in (np.array(ratio), np.array(single)):
        check(abs(values / values[0] - 1).max() < 1e-7 and abs(values[0]).min() > 1, 'mass poles')


# ---- 3. the numbers of weight two ---------------------------------------------------------

def spread(k, n):
    if n == 1:
        yield (k,)
        return
    for i in range(k + 1):
        for rest in spread(k - i, n - 1):
            yield (i,) + rest


def contents(weight, charge, head=(), fermions=0):
    """Multisets of sources J, K, R, f, g that fit, with the number of derivatives."""
    for n in range(10):
        for names in combinations_with_replacement('JKRfg', n):
            w = sum(WEIGHT[k] for k in names + head)
            q = sum(CHARGE[k] for k in names + head)
            left = weight - w
            if left < -1e-9 or abs(left - round(left)) > 1e-9 or q != charge:
                continue
            if sum(k in ODD for k in names + head) % 2 == fermions:
                yield names, int(round(left))


class Local:
    """All rotation invariant local functionals of one weight, modulo total derivatives."""

    def __init__(self, heads, weight, charge):
        self.groups = []
        for head in heads:
            for names, k in contents(weight, charge, head):
                fields = head + names
                if len(fields) < 2:                    # one label: zero or a total derivative
                    continue
                words = {}
                for d in spread(k, len(fields) - 1) if len(fields) > 1 else [()]:
                    word = Word(' '.join('d' * i + f for i, f in zip(d + (0,), fields)))
                    words.setdefault(tuple(sorted(zip(fields, d + (0,)))), word)
                words = [z for z in words.values() if z.size]
                if words:
                    self.reduce(fields, words)
        self.size = sum(b.shape[1] for _, b in self.groups)

    def reduce(self, fields, words):
        """Replace the contractions by an orthonormal basis of independent functionals."""
        size, n = sum(z.size for z in words), 24
        while True:
            frame = Frame(fields, n)
            a = self.stack(words, frame, fill(fields, n))
            u, s, v = np.linalg.svd(a / (np.linalg.norm(a, axis=1)[:, None] + 1e-300), full_matrices=False)
            r = rank_of(s)
            if r < .8 * n or n > size + 8:
                break
            n *= 2
        if r:
            self.groups.append((words, v[:r].conj().T))

    @staticmethod
    def stack(words, frame, config, cache=None):
        cache = {} if cache is None else cache
        return np.concatenate([z.values(frame, config, frame.full, cache) for z in words], 1)

    def __call__(self, frame, config):
        cache = {}
        return np.concatenate([np.zeros((frame.n, 0))] + [
            np.einsum('nk,kr->nr', self.stack(words, frame, config, cache), b) for words, b in self.groups], 1)


def rank_of(s, tol=1e-8):
    return int((s > tol * s[0]).sum()) if len(s) and s[0] > 0 else 0


def rank(a, gap=0):
    s = np.linalg.svd(a, compute_uv=False) if a.size else np.zeros(1)
    r = rank_of(s)
    check(gap == 0 or r in (0, len(s)) or s[r - 1] > gap * s[r], 'no gap')
    return r


def null(a, gap=1e4):
    """Null space; the singular values must have a clear gap."""
    _, s, v = np.linalg.svd(a, full_matrices=True)
    r = rank_of(s)
    check(r == len(s) or s[r - 1] > gap * s[r], 'no gap')
    return v[r:].conj()


def equations(heads, weight, charge, build):
    """Rows of a linear system, one block for each set of sources, until its rank is reached."""
    out = []
    for head in heads:
        for names, _ in contents(weight, charge, head):
            marks, n, have, block = head + names, 16, 0, []
            if len(marks) < 2:
                continue
            while True:
                frame = Frame(marks, n)
                value, size = build(frame, fill(marks, n), head)
                keep = np.linalg.norm(value, axis=1) > 1e-9 * size
                block.append(value[keep] / np.linalg.norm(value[keep], axis=1)[:, None])
                have += n
                a = np.concatenate(block)
                r = rank(a) if len(a) else 0
                if r < .8 * have:
                    break
                n = have
            out.append(a)
    return np.concatenate(out)


def sources_of(waves):
    return {k: v for k, v in waves.items() if k in 'JKRfg'}


def solve(weight, charge, general=False):
    """The consistency condition for numbers of one weight: the dimensions of the spaces of a0 and
    a1, the ranks of the changes, of the solutions and of both, and the number of free changes.
    In general the identity of the tensor may have numbers b as well."""
    one = [('e',), ('E',)]
    a0, a1 = Local(one, weight, charge), Local([h + ('T',) for h in one], weight, charge)
    u0, u1 = Local([()], weight, charge), Local([('T',)], weight, charge)
    b = Local([('x',)] if general else [], weight, charge)
    size = a0.size

    def renormalize(frame, waves, head):
        """The numbers in a, and those that a change (u0, u1) of the products makes."""
        moved = total(sources_of(waves), S(frame, waves))
        values = [a0(frame, waves), u0(frame, moved), u1(frame, moved)]
        return np.concatenate(values, 1), sum(np.linalg.norm(z, axis=1) for z in values) + 1e-30
    v = equations(one, weight, charge, renormalize)
    check(rank(v[:, :size]) == size == rank(v), 'the changes of a are in the list')
    trivial = np.linalg.lstsq(v[:, :size], v[:, size:], rcond=None)[0].T

    def consistency(frame, waves, head):
        """S_1 a(2) - S_2 a(1) - a(eta), with unknown numbers a1 linear in the tensor."""
        src, other = sources_of(waves), {'u': 'e', 'U': 'E'}
        e1 = {k: v for k, v in waves.items() if k in 'eE'}
        e2 = {other[k]: v for k, v in waves.items() if k in other}
        c1 = {**total(src, S(frame, {**src, **e1})), **e2}
        c2 = {**total(src, S(frame, {**src, **e2})), **e1}
        new = CLOSE(frame, waves)
        eta = {k: v for k, v in new.items() if k in 'eE'}
        p, q = (np.concatenate([a0(frame, c), a1(frame, c)], 1) for c in (c1, c2))
        r = np.concatenate([a0(frame, {**src, **eta}), np.zeros((frame.n, a1.size))], 1)
        value = np.concatenate([p - q - r, b(frame, {**src, 'x': new.get('x', {})})], 1)
        return value, sum(np.linalg.norm(z, axis=1) for z in (p, q, r)) + 1e-30
    a = equations([('e', 'u'), ('e', 'U'), ('E', 'U')], weight, charge, consistency)
    solutions = null(a)[:, :size]
    trivial = trivial / (abs(trivial).max(initial=0) or 1)
    free = rank(null(v[:, size:])[:, :u0.size]) if u0.size else 0
    both = np.concatenate([trivial, solutions])
    return size, a1.size, rank(trivial, 1e4), rank(solutions, 1e4), rank(both, 1e4), free


def check_numbers():
    # inversion and charge modulo four leave the weights 4, 2, 0
    seen = set()
    for n in product(range(4), repeat=5):
        for head, k in product('eE', range(5)):
            fields = dict(zip('JKRfg', n))
            fields[head] = 1
            weight = k + sum(WEIGHT[z] * m for z, m in fields.items())
            inversion = k + sum(KIND[z][0] * m for z, m in fields.items())
            if weight <= 4 and inversion % 2 == 0 and sum(CHARGE[z] * m for z, m in fields.items()) % 4 == 0:
                seen.add(weight)
    check(seen == {0, 2, 4}, 'weights')
    # solutions of the consistency condition lie in the span of the changes of the products
    check(solve(0, 0) == (2, 4, 0, 1, 1, 0), 'weight zero: one number for both currents')
    check(solve(2, 4) == (40, 169, 15, 5, 15, 0), 'weight two, charge four')
    check(solve(2, -4) == (40, 169, 15, 5, 15, 0), 'weight two, charge minus four')
    check(solve(2, 0) == (174, 886, 96, 26, 96, 1), 'weight two, charge zero')
    check(solve(2, 0, general=True) == (174, 886, 96, 101, 101, 1), 'with numbers in the identity of the tensor')


def check_symmetric_form():
    """A local divergence with a symmetric integral has a symmetric tensor."""
    for _ in range(5):
        p, c, sym = gauss(4), gauss(4, 4, 4), gauss(4, 4)
        c = c - c.transpose(0, 2, 1)                   # c_{lmn}, antisymmetric in m, n
        b = sym + sym.T + np.einsum('l,lmn->mn', p, c) / 2
        d = (c - c.transpose(1, 0, 2) - c.transpose(1, 2, 0)) / 2
        check(abs(d + d.transpose(1, 0, 2)).max() < 1e-12, 'the improvement is conserved')
        new = b - np.einsum('l,lmn->mn', p, d)
        check(abs(new - new.T).max() < 1e-12, 'symmetric')
        check(abs(np.einsum('m,mn->n', p, new - b)).max() < 1e-12, 'the same divergence')
    # the change of the tensor source under a translation is the symmetric derivative
    frame = Frame(['x', 'T'], 6)
    waves = fill(['x', 'T'], 6)
    moved = MOVED(frame, {'x': waves['x']})['T']
    t = np.einsum('nac,nbd->nabcd', frame.p(1), waves['x'][1])
    t = ((t + t.transpose(0, 2, 1, 4, 3)) / 2).reshape(6, 4, 4)
    check(abs(moved[1] - t).max() < 1e-12, 'symmetric derivative')


if __name__ == '__main__':
    check_operator()
    check_propagators(check_invariance())
    check_symmetric_form()
    check_numbers()
    print(f'{COUNT[0]} finite checks passed; estimates, limits and loop integrals are not tested.')
