"""Exact finite checks for overlap_joint_ward_identities_dec26.md.

The tables for the supercurrents are read from check_overlap_ward_numbers_dec26.py. This program adds
the tables for the stress tensor. Sources and fields are plane waves with nilpotent marks, in
two-component form, with small integers as momenta and polarizations. All values are integers, and a
bound shows that they fit into 64 bits.
An identity between invariant functionals holds if it holds on enough samples. The number of
independent functionals is counted with characters. The rank of the samples modulo a prime is a
lower bound for their rank. Null spaces are rational and are verified in integers, so they give
upper bounds for ranks.
No estimate of the packets, no limit and no loop integral is tested.
"""
import importlib.util
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import lcm
from pathlib import Path

import numpy as np


def load(name):
    spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(f'check_overlap_{name}_dec26.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


OLD, CONTACTS = load('ward_numbers'), load('current_contacts')
KIND, ODD, contents = OLD.KIND, OLD.ODD, OLD.contents
SOURCE, ETA = OLD.SOURCE, OLD.ETA
D_VECTOR, D_CHIRAL, D_MASS = OLD.D_VECTOR, OLD.D_CHIRAL, OLD.D_MASS
VECTOR, MASS, MASSBAR, FIRST, SECOND = OLD.VECTOR, OLD.MASS, OLD.MASSBAR, OLD.FIRST, OLD.SECOND
# The sources under a vector field x, and the parameter in (19). The old table has no rows for J, K.
MOVE = OLD.MOVE + """; J<dx J|0:-1/8 1:1/4 2:-1/8 3:1/4 4:1/4 6:1/2 8:1/4; J<x dJ|0:-1/2 2:-1/2;
K<dx K|0:-1/8 1:-1/8 2:1/4 3:1/2 4:1/4 5:1/4 6:1/4; K<x dK|0:-1/2 1:-1/2"""
TURN = """e<x de|0:1/2; e<dx e|0:-1/8 1:-1/4; E<x dE|0:1/2; E<dx E|0:-1/8 1:-1/4"""
# the fields under a vector field
X_VECTOR = """A<x a|0:-1/2; A<x b|0:-1/2; l<x dl|0:-1/2; l<dx l|0:-1/4 1:1/4; L<x dL|0:-1/2;
L<dx L|0:-1/4 1:1/4; D<x dD|0:1/2; D<dx D|0:1/4"""
X_CHIRAL = """p<x dp|0:1/2; q<x dq|0:1/2; F<x dF|0:1/2; G<x dG|0:1/2; c<x dc|0:-1/2; c<dx c|1:1/4;
C<x dC|0:-1/2; C<dx C|1:1/4; F<dx K c|0:1/36 1:-1/18 2:-1/18 3:-1/9; G<dx J C|0:1/36 1:-1/18 2:-1/18 3:-1/9"""
X_MASS = """p<x A|0:1/2; q<x A|0:-1/2"""
# Supersymmetry leaves one coefficient of the tensor with four currents free. The vector field fixes it.
ADDED = {'T J J K K p q': '0:1/6', 'T J J K K p p': '0:1/12', 'T J J K K q q': '0:1/12'}
CHIRAL = '; '.join(z.strip() + ' ' + ADDED.get(z.split('|')[0].strip(), '')
                   for z in OLD.CHIRAL.replace('\n', ' ').split(';'))

RNG = np.random.default_rng(20261226)
COUNT = [0]
E2 = np.array([[0, 1], [-1, 0]])
PRIMES = (2147483647, 2147483629, 2147483587, 2147483579, 2147483563)


def check(value, text):
    COUNT[0] += 1
    if not value:
        raise AssertionError(text)


def integers(*shape):
    return RNG.choice([-2, -1, 1, 2], shape)


# ---- plane waves with integer values ---------------------------------------------------

class Frame:
    """n samples; each mark has a parity and a momentum (n, 2, 2). Bits label marks. A bound frame
    has one sample, which majorizes all momenta, polarizations and signs."""

    def __init__(self, names, n, closed=True, fixed=None, bound=False):
        self.odd = [m in ODD for m in names]
        self.n, self.size, self.bound, self.closed = n, len(names), bound, closed
        self.full = (1 << self.size) - 1
        if fixed is None:
            fixed = integers(self.size, n, 2, 2)
            if closed:
                fixed[-1] = -fixed[:-1].sum(0)
        self.mom, self._p, self._s, self.dtype = fixed, {}, {}, float if bound else fixed.dtype

    def p(self, marks):
        if marks not in self._p:
            if self.bound:
                self._p[marks] = np.full((1, 2, 2), 2. * self.size)
            else:
                self._p[marks] = sum(self.mom[i] for i in range(self.size) if marks >> i & 1)
        return self._p[marks]

    def sign(self, a, b):
        if self.bound:
            return 1
        if (a, b) not in self._s:
            odd = [i for i in range(self.size) if self.odd[i]]
            swaps = sum(1 for j in odd if b >> j & 1 for i in odd if i > j and a >> i & 1)
            self._s[a, b] = -1 if swaps % 2 else 1
        return self._s[a, b]

    def tensor(self, t):
        return abs(t).astype(float) if self.bound else t

    def wave(self, name):
        shape = self.n, 2 ** KIND[name][0], 2 ** KIND[name][1]
        if self.bound:
            return np.full(shape, 4.)
        t = integers(*shape)
        if name == 'T':                                # a symmetric tensor
            s = t.reshape(self.n, 2, 2, 2, 2)
            t = (s + s.transpose(0, 2, 1, 4, 3)).reshape(shape)
        return 2 * t if name in 'Aw' else t            # so that the field strengths are integers

    def fill(self, names):
        out = {}
        for i, name in enumerate(names):
            out.setdefault(name, {})[1 << i] = self.wave(name)
        return out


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
        t = np.ones((), int)
        for _ in m:
            t = np.multiply.outer(t, E2)
        rows.append(np.transpose(t, np.argsort([i for pair in m for i in pair])).ravel())
    return np.array(rows, int).reshape(-1, 2 ** k)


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
        now = {0: np.ones((frame.n, 1, 1), frame.dtype)}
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

    def values(self, frame, config, target, cache, chosen=None):
        """(n, size): all contractions, or the chosen ones; the coefficient of the marks in target."""
        t = self.multiply(frame, config, target, cache).get(target)
        if t is None:
            return np.zeros((frame.n, self.size if chosen is None else len(chosen)), frame.dtype)
        up, down = frame.tensor(invariants(self.up)), frame.tensor(invariants(self.down))
        if chosen is None:
            half = np.einsum('nuv,jv->nuj', t, down)
            return np.einsum('iu,nuj->nij', up, half).reshape(frame.n, -1)
        i, j = np.divmod(np.array(chosen), len(down))
        return np.einsum('ku,nuk->nk', up[i], np.einsum('nuv,kv->nuk', t, down[j]))


def rows(table, scale):
    """The entries of a table times the scale, as integers."""
    for item in table.replace('\n', ' ').split(';'):
        head, tail = item.strip().split('|')
        numbers = {int(k): Fraction(v) * scale for k, v in (z.split(':') for z in tail.split())}
        assert all(v.denominator == 1 for v in numbers.values()), head
        yield head, {k: int(v) for k, v in numbers.items()}


def denominators(*tables):
    return lcm(*(Fraction(z.split(':')[1]).denominator for t in tables for item in t.split(';')
                 for z in item.split('|')[1].split()))


UNIT = denominators(VECTOR, CHIRAL, MASS, MASSBAR, FIRST, SECOND)


class Action:
    """UNIT times the functional of a table."""

    def __init__(self, table):
        self.items = []
        for head, numbers in rows(table, UNIT):
            word = Word(head)
            c = np.zeros(word.size, int)
            c[list(numbers)] = list(numbers.values())
            half = invariants(word.up).T @ c.reshape(len(matchings(word.up)), -1)
            self.items.append((word, half @ invariants(word.down)))

    def __call__(self, frame, config):
        """The value, and whether any term occurs."""
        cache, out, found = {}, np.zeros(frame.n, frame.dtype), False
        for word, c in self.items:
            t = word.multiply(frame, config, frame.full, cache).get(frame.full)
            if t is not None:
                out, found = out + np.einsum('uv,nuv->n', frame.tensor(c), t), True
        return out, found


class Rule:
    """A transformation: scale times the variation of each field, a sum of contracted products."""

    def __init__(self, table, scale):
        self.items = []
        low = [np.eye(1, dtype=int), E2, np.kron(E2, E2)]
        for head, numbers in rows(table, scale):
            name, text = head.split('<')
            word, (u, d) = Word(text), KIND[name]
            iu, iv = invariants(word.up + u), invariants(word.down + d)
            c = np.zeros((len(iu), len(iv)), int)
            for k, v in numbers.items():
                c[divmod(k, len(iv))] = v
            iu, iv = iu.reshape(len(iu), 2 ** word.up, 2 ** u), iv.reshape(len(iv), 2 ** word.down, 2 ** d)
            iu, iv = np.einsum('iux,xa->iua', iu, low[u]), np.einsum('jvy,yb->jvb', iv, low[d])
            self.items.append((name, word, np.einsum('iua,ivb->uvab', iu, np.einsum('ij,jvb->ivb', c, iv))))

    def __call__(self, frame, config):
        cache, out = {}, {}
        for name, word, c in self.items:
            for marks, t in word.multiply(frame, config, frame.full, cache, close=False).items():
                v = np.einsum('uvab,nuv->nab', frame.tensor(c), t)
                field = out.setdefault(name, {})
                field[marks] = field[marks] + v if marks in field else v
        return out


def with_curl(frame, config):
    """Add the two field strengths a, b of the vector field A, whose values are even."""
    if 'A' not in config:
        return config
    a, b, two = {}, {}, frame.tensor(E2)
    for marks, t in config['A'].items():
        p = frame.p(marks)
        x, y = np.einsum('nax,nby,xy->nab', p, t, two), np.einsum('nxa,nyb,xy->nab', p, t, two)
        a[marks] = ((x + x.swapaxes(1, 2)) // 2).reshape(-1, 4, 1)
        b[marks] = ((y + y.swapaxes(1, 2)) // 2).reshape(-1, 1, 4)
    return {**config, 'a': a, 'b': b}




# ---- counting functionals with characters ------------------------------------------------
# A character is a Counter {(i, j, k): n} for the weights i, j of the two groups SL(2) and k derivatives.

def times(a, b, order):
    out = Counter()
    for (i, j, k), m in a.items():
        for (x, y, z), n in b.items():
            if k + z <= order:
                out[i + x, j + y, k + z] += m * n
    return out


def scaled(a, i):
    return Counter({(i * x, i * y, i * k): n for (x, y, k), n in a.items()})


def power(a, r, order, odd):
    """The symmetric power of a character, or the antisymmetric one, by Newton's identities."""
    done = [Counter({(0, 0, 0): 1})]
    for n in range(1, r + 1):
        new = Counter()
        for i in range(1, n + 1):
            for key, m in times(scaled(a, i), done[n - i], order).items():
                new[key] += -m if odd and i % 2 == 0 else m
        assert all(m % n == 0 for m in new.values())
        done.append(Counter({key: m // n for key, m in new.items() if m}))
    return done[r]


@lru_cache(None)
def jets(name, order):
    """The components of a field and of its derivatives."""
    u, d = KIND[name]
    field = Counter({(0, 0, 0): 1})
    for _ in range(u):
        field = times(field, {(1, 0, 0): 1, (-1, 0, 0): 1}, 0)
    for _ in range(d):
        field = times(field, {(0, 1, 0): 1, (0, -1, 0): 1}, 0)
    if name == 'T':                                    # symmetric: spin (1, 1) and (0, 0)
        field = Counter({(i, j, 0): 1 for i in (-2, 0, 2) for j in (-2, 0, 2)}) + Counter({(0, 0, 0): 1})
    vector = Counter({(i, j, 1): 1 for i in (-1, 1) for j in (-1, 1)})
    out = Counter()
    for k in range(order + 1):
        for key, m in power(vector, k, order, False).items():
            out[key] += m
    return times(field, out, order)


@lru_cache(None)
def dimension(names, order):
    """The number of independent invariant local functionals of these fields, with this number of
    derivatives, modulo total derivatives. The polynomials in the momenta are a free module over
    those in the total momentum, if there are at least two fields."""
    assert len(names) >= 2
    out = Counter({(0, 0, 0): 1})
    for name, r in Counter(names).items():
        out = times(out, power(jets(name, order), r, order, name in ODD), order)
    for i, j in product((-1, 1), repeat=2):
        out = times(out, {(0, 0, 0): 1, (i, j, 1): -1}, order)
    return out[0, 0, order] - out[2, 0, order] - out[0, 2, order] + out[2, 2, order]


# ---- exact linear algebra ------------------------------------------------------------------

def echelon(m, p, reduced=False):
    """Row echelon form modulo p, and the pivot columns."""
    m, pivots, r = np.array(m % p, dtype=np.int64), [], 0
    for j in range(m.shape[1]):
        found = np.flatnonzero(m[r:, j])
        if not len(found):
            continue
        k = r + found[0]
        m[[r, k]] = m[[k, r]]
        m[r] = m[r] * pow(int(m[r, j]), -1, p) % p
        others = np.flatnonzero(m[:, j]) if reduced else r + np.flatnonzero(m[r:, j])
        others, columns = others[others != r], np.flatnonzero(m[r])
        if len(others):
            block = np.ix_(others, columns)
            m[block] = (m[block] - m[others, j][:, None] * m[r, columns]) % p
        pivots.append(j)
        r += 1
        if r == len(m):
            break
    return m[:r], pivots


def rank(m):
    """The rank modulo a prime. It is a lower bound for the rank."""
    return len(echelon(m, PRIMES[0])[1]) if m.size else 0


def is_zero(m, v):
    """m v = 0 for integer matrices. The number of primes suffices for the size of the entries."""
    bound = 2 * m.shape[1] * int(abs(m).max(initial=0)) * int(abs(v).max(initial=0))
    size = 1
    for p in PRIMES:
        a, b = m % p, v % p
        high, low = np.einsum('ij,jk->ik', a, b >> 16) % p, np.einsum('ij,jk->ik', a, b & 65535) % p
        if ((high * 65536 + low) % p).any():
            return False
        size *= p
        if size > bound:
            return True
    raise AssertionError('more primes are needed')


def fraction(residues):
    """The fraction with small numerator and denominator that has the given residues."""
    x, n = 0, 1
    for a, p in zip(residues, PRIMES):
        x, n = x + n * ((a - x) * pow(n, -1, p) % p), n * p
    r0, r1, s0, s1 = n, x, 0, 1
    while 2 * r1 * r1 > n:
        q = r0 // r1
        r0, r1, s0, s1 = r1, r0 - q * r1, s1, s0 - q * s1
    return Fraction(r1, s1)


def kernel(m):
    """An integer basis of the null space, as columns. The rank modulo p bounds its dimension from
    above, and the vectors are verified in integers. So the basis is complete."""
    n, forms = m.shape[1], []
    for use, prime in enumerate(PRIMES, 1):
        forms.append(echelon(m, prime, reduced=True))
        pivots = forms[0][1]
        assert all(f[1] == pivots for f in forms), 'a prime divides a minor'
        free = [j for j in range(n) if j not in set(pivots)]
        out = np.zeros((n, len(free)), np.int64)
        try:
            for i, j in enumerate(free):
                residues = [(-f[0][:, j]) % p for f, p in zip(forms, PRIMES)]
                column = {pivots[r]: fraction([int(z[r]) for z in residues]) for r in np.flatnonzero(residues[0])}
                scale = lcm(1, *(v.denominator for v in column.values()))
                out[j, i] = scale
                for r, v in column.items():
                    out[r, i] = int(v * scale)
            if is_zero(m, out):
                return out
        except OverflowError:
            pass
    raise AssertionError('no verified null space')


# ---- functionals and complete samples ----------------------------------------------------------

def spread(k, n):
    if n == 1:
        yield (k,)
        return
    for i in range(k + 1):
        for rest in spread(k - i, n - 1):
            yield (i,) + rest


def words_of(names, order):
    """Products that span the local functionals modulo total derivatives. The last field has no
    derivative."""
    seen = {}
    for d in spread(order, len(names) - 1):
        word = Word(' '.join('d' * i + f for i, f in zip(d + (0,), names)))
        seen.setdefault(tuple(sorted(zip(names, d + (0,)))), word)
    return [z for z in seen.values() if z.size]


def safe(values):
    """The values of a bound frame majorize all integers in a computation."""
    if not np.max(values, initial=0) < 2. ** 62:       # a guard, not counted as a check
        raise SystemExit('FAILED: integers of 64 bits')


def complete(names, order):
    """Samples on which an invariant functional of these fields vanishes only if it is zero. Also the
    first contractions that form a basis: pairs of a word and a list."""
    need, words = dimension(tuple(sorted(names)), order), words_of(names, order)
    if not need:
        return Frame(names, 1), None, []
    n = need + 4
    while True:
        frame, parts, got = Frame(names, n), [], 0
        waves, cache = frame.fill(names), {}
        for word in words:
            parts.append((word, np.concatenate([word.values(*z) for z in slices(frame, waves)])))
            got += word.size
            if got >= need and rank(np.concatenate([v for _, v in parts], 1)) == need:
                break
        else:
            n += 10
            check(n < 4 * need + 60, 'the products span the space')
            continue
        break
    bound = Frame(names, 1, bound=True)
    safe([word.values(bound, bound.fill(names), bound.full, {}).max() for word, _ in parts])
    pivots, basis, start = echelon(np.concatenate([v for _, v in parts], 1), PRIMES[0])[1], [], 0
    for word, v in parts:
        chosen = [j - start for j in pivots if start <= j < start + word.size]
        if chosen:
            basis.append((word, chosen))
        start += word.size
    return frame, waves, basis


def slices(frame, waves, size=8):
    """The same samples in small portions, as arguments of Word.values."""
    for i in range(0, frame.n, size):
        part = Frame.__new__(Frame)
        part.__dict__.update(frame.__dict__)
        part.mom, part._p = frame.mom[:, i:i + size], {}
        part.n = part.mom.shape[1]
        yield part, {k: {m: t[i:i + size] for m, t in f.items()} for k, f in waves.items()}, frame.full, {}


# ---- 1. the tables of the vector field ---------------------------------------------------------------

def check_tables():
    """MOVE and TURN against (3) and (7) in the program of the contacts note."""
    old, one = CONTACTS, denominators(MOVE, TURN)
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

    def whole(*shape):
        return RNG.integers(-3, 4, shape).astype(complex)
    move, turn = Rule(MOVE, one), Rule(TURN, one)
    p, k, xi = whole(4), whole(4), whole(4)
    moment = np.array([[np.einsum('m,mac->ac', z, vec)] for z in (p, k)])

    def compare(mine, value, text):
        for name in 'JKRfgT':
            a = mine.get(name, {}).get(3, np.zeros((1, 1)))
            check(abs(a + one * spinor(name, value[name])).max() < 1e-9, text + name)
    x = {'x': {1: np.einsum('m,mac->ac', xi, vec)[None]}}
    lifted = old.lift(xi)
    for name, shape in dict(J=(4, 2), K=(4, 2), R=(4,), f=(), g=()).items():
        frame, t = Frame(['x', name], 1, closed=False, fixed=moment), whole(*shape)
        value = old.shift(lifted, p, old.Label(**{name: old.lift(t)}), k)
        compare(move(frame, {**x, name: {2: spinor(name, t)[None]}}),
                {z: value[z][..., 0] for z in 'JKRfgT'}, 'the vector field on ' + name)
    frame = Frame(['x'], 1, closed=False, fixed=moment[:1])
    sym = np.einsum('m,n->mn', p, xi)
    moved = move(frame, x)['T'][1][0]
    check(abs(moved - one * spinor('T', (sym + sym.T) / 2)).max() < 1e-9, 'the source of the tensor')
    for side in (0, 1):                                # the current first: p, and the vector field: k
        eps, shape = whole(2), (1, 2, 1) if side == 0 else (1, 1, 2)
        frame = Frame(['x', 'eE'[side]], 1, closed=False, fixed=moment[::-1])
        mine = turn(frame, {**x, 'eE'[side]: {2: (eps @ low[side]).reshape(shape)}})['eE'[side]][3]
        a, b = old.turned(side, old.lift(eps), lifted)
        eta = np.einsum('m,ma->a', p, a[..., 0]) + np.einsum('m,ma->a', k, b[..., 0])
        check(abs(mine + one * (eta @ low[side]).reshape(shape)).max() < 1e-9, 'the parameter in the commutator')


# ---- 2. free multiplets ----------------------------------------------------------------------------------

SCALE = dict(OLD.WEIGHT, p=1, q=1, F=2, G=2, c=1.5, C=1.5, A=1, l=1.5, L=1.5, D=2, w=0)
BOSONS, FERMIONS = 'pqFGAD', 'cClL'


def backgrounds():
    """Sets of sources of total weight at most three."""
    for n in range(7):
        for names in combinations_with_replacement('JKRfg', n):
            if sum(SCALE[z] for z in names) <= 3:
                yield names


def identity(names, weight, build, text):
    """A functional of these fields, each once, is zero. The weight does not count the mass. The
    functional vanishes if it does on complete samples. Returns whether any term occurs."""
    k = weight - sum(SCALE[z] for z in names)
    if k < 0 or k != int(k):
        return False
    bound = Frame(names, 1, bound=True)
    size, found = build(bound, bound.fill(names))
    if found and dimension(tuple(sorted(names)), int(k)):
        safe(size)
        frame, waves, _ = complete(names, int(k))
        check(all((build(*z[:2])[0] == 0).all() for z in slices(frame, waves, 32)), text)
    return found


def values(frame, *parts):
    """The sum of actions, each at its own configuration, and whether any term occurs."""
    out = [action(frame, with_curl(frame, config)) for action, config in parts]
    return sum(v for v, _ in out), any(found for _, found in out)


def pairing(frame, field, wave):
    """The invariant pairing of a field with a wave of the same kind that has the last mark."""
    out, last = np.zeros(frame.n, frame.dtype), 1 << frame.size - 1
    if frame.full ^ last not in field:
        return out, False
    t, x = field[frame.full ^ last], wave[last]
    for k in (1, 2):                                   # lower the indices of x
        for i in range(int(np.log2(x.shape[k]))):
            shape, old = x.shape[:k] + (2 ** i, 2, -1) + x.shape[k + 1:], x.shape
            x = np.tensordot(x.reshape(shape), frame.tensor(E2), (k + 1, 1))
            x = np.moveaxis(x, -1, k + 1).reshape(old)
    return np.einsum('nab,nab->n', t, x), True


def check_actions():
    """The equations (6), and (a), of the numbers note, for the supercurrents and for a vector field."""
    vector, chiral, mass, massbar, first, second = map(Action, (VECTOR, CHIRAL, MASS, MASSBAR, FIRST, SECOND))
    step = 2 * denominators(SOURCE, D_VECTOR, D_CHIRAL, D_MASS, MOVE, X_VECTOR, X_CHIRAL, X_MASS)
    rules = {'eE': [Rule(z, step) for z in (SOURCE, D_VECTOR, D_CHIRAL, D_MASS)],
             'x': [Rule(z, step) for z in (MOVE, X_VECTOR, X_CHIRAL, X_MASS)]}
    cases = {'vector': (4, vector, None, 'AlLD'), 'chiral': (4, chiral, None, 'pqFGcC'),
             'mass': (3, mass, None, 'pqFGcC'), 'massbar': (3, massbar, None, 'pqFGcC'),
             'first': (3, first, chiral, BOSONS + FERMIONS), 'second': (2, second, first, 'AlLDpqFGcC')}
    for heads, (on_sources, on_vector, on_chiral, on_mass) in rules.items():
        for case, (weight, action, other, fields) in cases.items():
            def build(frame, waves):
                """The change of the action with the sources and the fields, and with the mass of the other."""
                full = with_curl(frame, waves)
                moved = total(waves, on_sources(frame, waves), on_vector(frame, full), on_chiral(frame, full))
                return values(frame, (action, moved), *([(other, total(waves, on_mass(frame, full)))] if other else []))
            seen = [identity((head,) + sources + pair, weight, build, f'the invariance of {case} under {heads}')
                    for head in heads for sources in backgrounds() for pair in combinations_with_replacement(fields, 2)]
            check(sum(seen) > 3, 'an empty test')
        check({name for name, _, _ in on_mass.items} <= set('pqFGcC'), 'the image of the mass term')
        # the transformations are zero on the gauge directions, order by order in m
        for power in (0, 1):
            seen = 0
            for image in 'AlLDpqFGcC':
                def build(frame, waves):
                    w, minus = waves['w'][2], 1 if frame.bound else -1
                    rest = {k: v for k, v in waves.items() if k in 'eExJKRfg'}
                    a = with_curl(frame, total(rest, {'A': {2: minus * frame.p(2) * w}}))
                    if power:
                        shift = {'p': {2: w}, 'q': {2: minus * w}}
                        out = total(on_mass(frame, a), on_chiral(frame, total(rest, shift)))
                    else:
                        out = total(on_vector(frame, a), on_chiral(frame, a))
                    return pairing(frame, out.get(image, {}), waves[image])
                for head in heads:
                    for sources in backgrounds():
                        names = (head, 'w') + sources + (image,)
                        # the pairing of a field of weight s with its image has the weight 2 s - power
                        seen += identity(names, 2 * SCALE[image] - power, build, 'the gauge directions')
            check(seen, 'an empty test')
    used = {name for z in (vector, second) for word, _ in z.items for name in word.names}
    check(not used & set('pqFGcC'), 'the vector actions')
    # A -> A - dw, p -> p + m w, q -> q - m w at first order in the tensor
    for weight, lead, other in ((4, vector, None), (3, first, chiral), (2, second, first)):
        def build(frame, waves):
            w = waves['w'][1]
            rest = {k: v for k, v in waves.items() if k != 'w'}
            minus = 1 if frame.bound else -1
            parts = [(lead, total(rest, {'A': {1: minus * frame.p(1) * w}}))]
            shift = {'p': {1: w}, 'q': {1: minus * w}}
            return values(frame, *parts + ([(other, total(rest, shift))] if other else []))
        seen = [identity(('w',) + sources + tensor + (z,), weight, build, 'gauge invariance')
                for sources in backgrounds() for tensor in ((), ('T',)) for z in BOSONS + FERMIONS]
        check(any(seen), 'an empty test')


# ---- 3. weight two ------------------------------------------------------------------------------------------

class Basis:
    """A basis of the invariant local functionals of one weight and charge, modulo total derivatives."""

    def __init__(self, heads, weight, charge, only=None):
        self.groups, self.samples = [], []
        for head in heads:
            for names, k in contents(weight, charge, head):
                if len(head + names) > 1 and only in (None, names):    # one label: zero or a total derivative
                    frame, waves, basis = complete(head + names, k)
                    if basis:
                        self.groups += basis
                        self.samples.append((head + names, frame, waves))
        self.size = sum(len(chosen) for _, chosen in self.groups)

    def __call__(self, frame, config):
        cache = {}
        return np.concatenate([np.zeros((frame.n, 0), frame.dtype)] + [
            word.values(frame, config, frame.full, cache, chosen) for word, chosen in self.groups], 1)


FINE = denominators(SOURCE, ETA, MOVE, TURN)
ON_J, CLOSE, ON_X, BACK = (Rule(z, FINE) for z in (SOURCE, ETA, MOVE, TURN))
CURRENT = {'e': 'K', 'E': 'J'}                         # the current that gives the tensor with this parameter


def sources_of(config):
    return {k: v for k, v in config.items() if k in 'JKRfg'}


def sampled(build, names, frame, waves):
    """The values of build at the samples, in small portions, after a bound for the integers."""
    bound = Frame(names, 1, bound=True)
    safe(build(bound, bound.fill(names)))
    return np.concatenate([build(*z[:2]) for z in slices(frame, waves)])


def without_factors(m):
    """Divide each column by the greatest common divisor of its entries."""
    g = np.gcd.reduce(m, axis=0)
    return m // np.where(g, g, 1)


def times_small(m, v):
    """The product of integer matrices, after a bound."""
    safe(float(abs(m).max(initial=0)) * float(abs(v).sum(0).max(initial=0)))
    return m @ v


def check_weight_two(charge, sizes, ranks, alone, freedom):
    """All a with (15) and (20) for b = 0 are of the form S u with T u = 0. Let A a + B c = 0 be (15) and (20) at
    samples, where c contains the coefficients of a1 and b1. Let R be the map u -> S u on the null space of T. The
    solutions a have the dimension dim a - rank (A B) + rank B. Those in the image of R have the dimension
    rank R - rank (A R, B) + rank B. So it suffices that dim a - rank (A B) <= rank R - rank (A R, B). This needs lower
    bounds for the ranks of (A B) and R, and an upper bound for the rank of (A R, B)."""
    one = [('e',), ('E',)]
    a0, a1 = Basis(one, 2, charge), Basis([h + ('T',) for h in one], 2, charge)
    u0, u1, b0 = Basis([()], 2, charge), Basis([('T',)], 2, charge), Basis([('x',)], 2, charge)
    b1 = Basis([('x', 'T')], 2, charge, only=('J', 'K'))

    def change(rule):
        def build(frame, config):
            """FINE times S u or T u for all pairs u = (u0, u1)."""
            moved = total(sources_of(config), rule(frame, {k: v for k, v in config.items() if k != 'T'}))
            return np.concatenate([u0(frame, moved), u1(frame, moved)], 1)
        return build
    on_j, on_x = change(ON_J), change(ON_X)
    along_j, along_x = (np.concatenate([sampled(build, *z) for z in basis.samples])
                        for build, basis in ((on_j, a0), (on_x, b0)))
    fixed = kernel(along_x)                            # all u with T u = 0, since the samples are complete
    image = rank(times_small(along_j, fixed))
    free = kernel(np.concatenate([along_j, along_x]))
    check((a0.size, a1.size, b0.size, b1.size, u0.size, u1.size) == sizes, 'dimensions')

    def two_currents(frame, waves):
        """(15): FINE times S_1 a(2) - S_2 a(1) - a(eta), and FINE^2 times it for a = S u."""
        src, other, s = sources_of(waves), {'u': 'e', 'U': 'E'}, 1 if frame.bound else -1
        e1 = {k: v for k, v in waves.items() if k in 'eE'}
        e2 = {other[k]: v for k, v in waves.items() if k in other}
        c1 = {**total(src, ON_J(frame, {**src, **e1})), **e2}
        c2 = {**total(src, ON_J(frame, {**src, **e2})), **e1}
        c3 = {**src, **{k: v for k, v in CLOSE(frame, waves).items() if k in 'eE'}}
        return np.concatenate([a0(frame, c1) + s * a0(frame, c2) + s * a0(frame, c3),
                               a1(frame, c1) + s * a1(frame, c2), np.zeros((frame.n, b1.size), frame.dtype),
                               on_j(frame, c1) + s * on_j(frame, c2) + s * on_j(frame, c3)], 1)

    def current_and_tensor(frame, waves):
        """(20): FINE times a(T j) + a1(dx; j) - a(eta) - b1(theta; j), and FINE^2 times it for a = S u."""
        src, s = sources_of(waves), 1 if frame.bound else -1
        e = {k: v for k, v in waves.items() if k in 'eE'}
        c1 = {**total(src, ON_X(frame, {**src, 'x': waves['x']})), **e}
        c3 = {**src, **BACK(frame, waves)}
        tensor = ON_J(frame, {**src, **e}).get('T', {})
        return np.concatenate([a0(frame, c1) + s * a0(frame, c3), a1(frame, c1),
                               b1(frame, {**src, 'x': waves['x'], 'T': tensor}),
                               on_j(frame, c1) + s * on_j(frame, c3)], 1)
    unknowns, blocks = a0.size + a1.size + b1.size, []
    pairs = (two_currents, (('e', 'u'), ('e', 'U'), ('E', 'U'))), (current_and_tensor, (('x', 'e'), ('x', 'E')))
    first = 0                                          # the number of blocks from (15)
    for build, heads in pairs:
        first = first or len(blocks)
        for head in heads:
            for names, _ in contents(2, charge, head):
                rest = list(names)
                if head[0] == 'x' and CURRENT[head[1]] in rest:
                    rest.remove(CURRENT[head[1]])
                    if rest != ['J', 'K']:             # other sets need more of b1, and are not used
                        continue
                n, size, found, marks = 16, 0, [], head + names
                while True:
                    frame = Frame(marks, n)
                    found.append(sampled(build, marks, frame, frame.fill(marks)))
                    block = np.concatenate(found)
                    pivots = echelon(block[:, :unknowns].T, PRIMES[0])[1]
                    if len(pivots) == size:            # the last samples give no new condition
                        break
                    n, size = max(16, len(pivots) // 2), len(pivots)
                blocks.append(block[pivots])
    system = np.concatenate(blocks)
    other = system[:, a0.size:unknowns]
    both = rank(system[:, :unknowns])
    composed = without_factors(np.concatenate([times_small(system[:, unknowns:], fixed), other], 1))
    upper = composed.shape[1] - kernel(composed).shape[1]
    check(a0.size - both <= image - upper, 'all solutions are changes that keep the identity of the tensor')
    check((fixed.shape[1], both, image, upper) == ranks, 'ranks')
    part = np.concatenate(blocks[:first])
    count = a0.size - rank(part[:, :unknowns]) + rank(part[:, a0.size:unknowns])
    check(count == alone, 'the number of solutions of (15) alone, modulo a prime')
    check(rank(other) == upper, 'all these changes solve (15) and (20)')
    # Theorem 1 (c)
    check((free.shape[1], rank(free[:u0.size])) == freedom, 'the freedom in weight two')
    names, start = set(), 0
    for word, chosen in u0.groups:
        if free[start:start + len(chosen)].any():
            names.add(''.join(word.names))
        start += len(chosen)
    expected = set() if charge else {'JK', 'RR', 'fg', 'JKR', 'JJf', 'KKg', 'JJKK'}
    check(names == expected, 'the terms of the free functional')


SECTORS = {0: ((174, 886, 483, 492, 22, 81), (22, 1310, 21, 1157), 26, (1, 1)),
           4: ((40, 169, 84, 0, 5, 10), (5, 179, 5, 144), 5, (0, 0)),
           -4: ((40, 169, 84, 0, 5, 10), (5, 179, 5, 144), 5, (0, 0))}

PARTS = [(check_tables,), (check_actions,)] + [(check_weight_two, sector) + SECTORS[sector] for sector in SECTORS]


def run(number):
    """One part, with its own random numbers. Returns the number of checks."""
    global RNG
    RNG, COUNT[0] = np.random.default_rng([20261226, number]), 0
    PARTS[number][0](*PARTS[number][1:])
    return COUNT[0]


if __name__ == '__main__':
    with ProcessPoolExecutor(4) as pool:               # each process needs about 0.6 GB
        counts = list(pool.map(run, reversed(range(len(PARTS)))))
    print(f'{sum(counts)} exact checks passed; estimates, limits and loop integrals are not tested.')
