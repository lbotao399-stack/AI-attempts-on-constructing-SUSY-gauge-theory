"""Independent exact finite controls for P07. Not a physical gauge integral."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod


def partitions(xs):
    if not xs:
        yield []
        return
    head, *tail = xs
    for pi in partitions(tail):
        yield [(head,)] + pi
        for i in range(len(pi)):
            yield pi[:i] + [(head,) + pi[i]] + pi[i+1:]


def avg(p, f):
    return sum((x*y for x, y in zip(p, f)), Q(0))


def cumulant(p, fs):
    return sum(((-1)**(len(pi)-1) * factorial(len(pi)-1) *
                prod(avg(p, [prod(fs[i][s] for i in block)
                             for s in range(len(p))]) for block in pi)
                for pi in partitions(list(range(len(fs))))), Q(0))


hp = [Q(2, 11), Q(3, 11), Q(6, 11)]
tagp = [[Q(1, 3), Q(1, 4), Q(2, 5)],
        [Q(2, 3), Q(3, 4), Q(1, 5)],
        [Q(1, 2), Q(1, 3), Q(4, 5)]]
# Literal scores at fixed V; all within [-1, 1].
sv = [[[-Q(1, 2), Q(1)], [-Q(1), Q(1, 3)], [-Q(2, 3), Q(3, 4)]],
      [[-Q(1), Q(1, 4)], [-Q(1, 4), Q(2, 3)], [-Q(3, 5), Q(1)]],
      [[-Q(2, 5), Q(3, 5)], [-Q(4, 5), Q(1, 5)], [-Q(1), Q(1)]]]
states = [(h, ts) for h in range(3) for ts in product(range(2), repeat=3)]
p = [hp[h] * prod(tagp[h][b] if ts[b] else 1-tagp[h][b]
                  for b in range(3)) for h, ts in states]
assert sum(p) == 1 and all(x > 0 for x in p)
Fh = [Q(2), Q(0), Q(-5)]  # A signed-kernel slot after a fixed H-measurable event.
F = [Fh[h] for h, _ in states]
means, variances, thirds, full, residue = [], [], [], [], []
for b in range(3):
    mb, vb, tb = [], [], []
    for h in range(3):
        pb = [1-tagp[h][b], tagp[h][b]]
        m = avg(pb, sv[h][b])
        v = avg(pb, [(x-m)**2 for x in sv[h][b]])
        t = avg(pb, [(x-m)**3 for x in sv[h][b]])
        assert 0 <= v <= 1 and abs(t) <= 2
        mb.append(m); vb.append(v); tb.append(t)
    means.append(mb); variances.append(vb); thirds.append(tb)
    sb = [sv[h][b][ts[b]] for h, ts in states]
    full.append(sb)
    residue.append([sb[s]-mb[h] for s, (h, _) in enumerate(states)])

checks = 0
for b, c in product(range(3), repeat=2):
    expected = cumulant(hp, [Fh, means[b], means[c]])
    if b == c:
        expected += cumulant(hp, [Fh, variances[b]])
    assert cumulant(p, [F, full[b], full[c]]) == expected
    residual_expected = cumulant(hp, [Fh, variances[b]]) if b == c else 0
    assert cumulant(p, [F, residue[b], residue[c]]) == residual_expected
    checks += 2
for b, c, d in product(range(3), repeat=3):
    expected = cumulant(hp, [Fh, means[b], means[c], means[d]])
    if b == c:
        expected += cumulant(hp, [Fh, variances[b], means[d]])
    if b == d:
        expected += cumulant(hp, [Fh, variances[b], means[c]])
    if c == d:
        expected += cumulant(hp, [Fh, variances[c], means[b]])
    if b == c == d:
        expected += cumulant(hp, [Fh, thirds[b]])
    assert cumulant(p, [F, full[b], full[c], full[d]]) == expected
    residual_expected = cumulant(hp, [Fh, thirds[b]]) if b == c == d else 0
    assert cumulant(p, [F, residue[b], residue[c], residue[d]]) == residual_expected
    checks += 2
print('PASS conditional-tag decompositions and centered residuals:', checks, 'exact identities')

w = [Q(1), Q(2), Q(4)]
mass = avg(hp, list(map(abs, Fh)))
twosum = sum(w[b]*w[c]*abs(cumulant(p, [F, residue[b], residue[c]]))
             for b, c in product(range(3), repeat=2))
threesum = sum(w[b]*w[c]*w[d]*abs(cumulant(p, [F, residue[b], residue[c], residue[d]]))
               for b, c, d in product(range(3), repeat=3))
assert twosum <= mass * sum(x*x for x in w)
assert threesum <= 4 * mass * sum(x*x*x for x in w)
print('PASS residual weighted bounds:', twosum, threesum)

# Compare source-tilted cumulants with original cumulants independently.
G = [Q([0, 2, 3][h]) for h, _ in states]
g = avg(p, G)
pg = [p[s]*G[s]/g for s in range(len(p))]
delta = [avg(pg, f)-avg(p, f) for f in full]
dc = [[cumulant(pg, [full[b], full[c]])-cumulant(p, [full[b], full[c]])
       for c in range(3)] for b in range(3)]
checks = 0
for b, c in product(range(3), repeat=2):
    expected = g*(dc[b][c]+delta[b]*delta[c])
    assert cumulant(p, [G, full[b], full[c]]) == expected
    checks += 1
for b, c, d in product(range(3), repeat=3):
    dt = cumulant(pg, [full[b], full[c], full[d]])-cumulant(p, [full[b], full[c], full[d]])
    expected = g*(dt+delta[b]*dc[c][d]+delta[c]*dc[b][d]+delta[d]*dc[b][c]
                  +delta[b]*delta[c]*delta[d])
    assert cumulant(p, [G, full[b], full[c], full[d]]) == expected
    checks += 1
print('PASS source-tilted score coordinates:', checks, 'exact identities')

# A bond-tag-dependent rough flag violates the H-measurability premise.
pp = [Q(1, 4)]*4
x = [-1, -1, 1, 1]
y = [-1, 1, -1, 1]
event = [int(a == b) for a, b in zip(x, y)]
bad = cumulant(pp, [event, x, y])
assert bad == Q(1, 2)
print('NEGATIVE tag-dependent rough flag: actual =', bad, '; false conditional-mean shortcut = 0')
print('All independent finite controls passed; no physical mixing or continuum inference.')
