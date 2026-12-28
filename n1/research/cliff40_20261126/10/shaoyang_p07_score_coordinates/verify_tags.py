#!/usr/bin/env python3
"""Exact finite controls for physical tag conditioning, NOT a gauge integral."""
from fractions import Fraction as Q
from itertools import product, combinations, permutations
from math import factorial, prod


def partitions(xs):
    if not xs:
        yield []
        return
    x, *tail = xs
    for p in partitions(tail):
        yield [(x,)] + p
        for i in range(len(p)):
            yield p[:i] + [(x,) + p[i]] + p[i + 1:]


PARTS = {n: list(partitions(list(range(n)))) for n in range(1, 5)}


def mean(p, f):
    return sum((a * b for a, b in zip(p, f)), Q(0))


def cumulant(p, fs):
    return sum(((-1) ** (len(pi) - 1) * factorial(len(pi) - 1) *
                prod(mean(p, [prod(fs[j][s] for j in B)
                              for s in range(len(p))]) for B in pi)
                for pi in PARTS[len(fs)]), Q(0))


def qmul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def qconj(x):
    return (x[0], -x[1], -x[2], -x[3])


def determinant(a):
    n = len(a)
    out = Q(0)
    for pi in permutations(range(n)):
        inv = sum(pi[i] > pi[j] for i in range(n) for j in range(i+1, n))
        out += (-1)**inv * prod(a[i][pi[i]] for i in range(n))
    return out


def assert_psd(a):
    for k in range(1, len(a) + 1):
        for I in combinations(range(len(a)), k):
            assert determinant([[a[i][j] for j in I] for i in I]) >= 0


def pmul(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            if not i & j:
                out[i | j] = out.get(i | j, Q(0)) + x*y
    return out


def pexp(a, n):
    out = {0: Q(1)}
    power = {0: Q(1)}
    for k in range(1, n+1):
        power = pmul(power, a)
        for m, v in power.items():
            out[m] = out.get(m, Q(0)) + v / factorial(k)
    return out


def plog(a, n):
    assert a.get(0) == 1
    b = {m: v for m, v in a.items() if m}
    out = {}
    power = {0: Q(1)}
    for k in range(1, n+1):
        power = pmul(power, b)
        for m, v in power.items():
            out[m] = out.get(m, Q(0)) + Q((-1)**(k-1), k)*v
    return out


C = Q(3, 2)
PH = [Q(2, 10), Q(3, 10), Q(5, 10)]
NB = 3
TAGS = list(product([0, 1], repeat=NB))
VECTORS = [(Q(1), Q(0), Q(0)), (Q(0), Q(1), Q(0)),
           (Q(0), Q(0), Q(1)), (Q(3, 5), Q(4, 5), Q(0)),
           (Q(0), Q(3, 5), Q(4, 5)), (Q(4, 5), Q(0), Q(3, 5)),
           (Q(-1), Q(0), Q(0)), (Q(0), Q(-1), Q(0)),
           (Q(0), Q(0), Q(-1))]
DIRS = VECTORS[:3]
PROBS = [[Q(2+h+b, 5+h+2*b) for b in range(NB)] for h in range(3)]
QBASE = {}
for h, b, t in product(range(3), range(NB), range(2)):
    v = VECTORS[(3*h+2*b+t) % len(VECTORS)]
    q = (Q(3, 5), *(Q(4, 5)*x for x in v))
    assert sum(x*x for x in q) == 1
    QBASE[h, b, t] = q

# All predictions have q0=3/5, so the same exact base SU(2) noise factor
# exp[-c(1-q0)]/z cancels. This is a finite algebra fixture, not a claim
# that these states are an admissible Wilson/October physical configuration.
PT = [[prod(PROBS[h][b] if t[b] else 1-PROBS[h][b] for b in range(NB))
       for t in TAGS] for h in range(3)]
assert all(sum(p) == 1 for p in PT)
STATES = [(h, t) for h in range(3) for t in TAGS]
P = [PH[h]*PT[h][TAGS.index(t)] for h, t in STATES]
assert sum(P) == 1


def cond_mean(f):
    return [mean(PT[h], f[h*len(TAGS):(h+1)*len(TAGS)]) for h in range(3)]


def cond_cum(fs):
    return [cumulant(PT[h], [f[h*len(TAGS):(h+1)*len(TAGS)] for f in fs])
            for h in range(3)]


def lift(f):
    return [f[h] for h, _ in STATES]


SCORE = {}
MEANS = {}
for b, a in product(range(NB), range(3)):
    gen = (Q(0), *DIRS[a])
    f = [C*qmul(gen, qconj(QBASE[h, b, t[b]]))[0] for h, t in STATES]
    SCORE[b, a] = f
    MEANS[b, a] = cond_mean(f)
    assert all(abs(x) <= C for x in f)

SIGMA = {}
matrix_cases = 0
for b, h in product(range(NB), range(3)):
    sig = [[cond_cum([SCORE[b, a], SCORE[b, d]])[h]
            for d in range(3)] for a in range(3)]
    SIGMA[b, h] = sig
    assert_psd(sig)
    assert_psd([[C*C*(i == j)-sig[i][j] for j in range(3)] for i in range(3)])
    matrix_cases += 1
for b in range(NB):
    avg = [[mean(PH, [SIGMA[b, h][i][j] for h in range(3)])
            for j in range(3)] for i in range(3)]
    for h, sign in product(range(3), [-1, 1]):
        assert_psd([[C*C*(i == j)+sign*(SIGMA[b, h][i][j]-avg[i][j])
                     for j in range(3)] for i in range(3)])
        matrix_cases += 1
print('PASS physical vector covariance intervals:', matrix_cases, 'exact matrix cases')


def full_total_cumulance(fs):
    return sum((cumulant(PH, [cond_cum([fs[j] for j in B]) for B in pi])
                for pi in PARTS[len(fs)]), Q(0))


FH = [Q(-3), Q(0), Q(5)]  # source times an H-measurable rough event
F = lift(FH)
M = mean(P, list(map(abs, F)))
weights = [Q(1), Q(2), Q(4)]
W1, W2, W3 = (sum(w**j for w in weights) for j in [1, 2, 3])
labels = list(product(range(NB), range(3)))
counts = [0, 0]
for la, lb in product(labels, repeat=2):
    b, a = la
    q, d = lb
    v = cond_cum([SCORE[la], SCORE[lb]])
    correction = cumulant(PH, [FH, v]) if b == q else Q(0)
    target = cumulant(PH, [FH, MEANS[la], MEANS[lb]]) + correction
    direct = cumulant(P, [F, SCORE[la], SCORE[lb]])
    assert direct == target
    assert direct == full_total_cumulance([F, SCORE[la], SCORE[lb]])
    assert abs(correction) <= C*C*M
    eps = [[s-m for s, m in zip(SCORE[l], lift(MEANS[l]))] for l in [la, lb]]
    assert cumulant(P, [F, *eps]) == correction
    counts[0] += 1

for labs in product(labels, repeat=3):
    scores = [SCORE[l] for l in labs]
    means = [MEANS[l] for l in labs]
    target = cumulant(PH, [FH, *means])
    for i, j in combinations(range(3), 2):
        k = 3-i-j
        if labs[i][0] == labs[j][0]:
            cc = cond_cum([scores[i], scores[j]])
            term = cumulant(PH, [FH, cc, means[k]])
            assert abs(term) <= 2*C**3*M
            target += term
    third = Q(0)
    if len({l[0] for l in labs}) == 1:
        tc = cond_cum(scores)
        assert all(abs(t) <= 2*C**3 for t in tc)
        third = cumulant(PH, [FH, tc])
        assert abs(third) <= 4*C**3*M
        target += third
    assert cumulant(P, [F, *scores]) == target
    eps = [[s-m for s, m in zip(f, lift(m))] for f, m in zip(scores, means)]
    assert cumulant(P, [F, *eps]) == third
    counts[1] += 1
print('PASS two/three score and residual-score collision identities:', counts)

for colors in product(range(3), repeat=2):
    actual = latent = Q(0)
    for b, q in product(range(NB), repeat=2):
        a, d = colors
        w = weights[b]*weights[q]
        actual += w*abs(cumulant(P, [F, SCORE[b, a], SCORE[q, d]]))
        latent += w*abs(cumulant(PH, [FH, MEANS[b, a], MEANS[q, d]]))
    assert actual <= latent+C*C*M*W2
for colors in product(range(3), repeat=3):
    actual = latent = Q(0)
    for bonds in product(range(NB), repeat=3):
        labs = list(zip(bonds, colors))
        w = prod(weights[b] for b in bonds)
        actual += w*abs(cumulant(P, [F, *(SCORE[l] for l in labs)]))
        latent += w*abs(cumulant(PH, [FH, *(MEANS[l] for l in labs)]))
    assert actual <= latent+6*C**3*M*W2*W1+4*C**3*M*W3
print('PASS ordered weighted collision bounds for all 9 color pairs and 27 triples')

# A genuine tag-dependent event. Its probability retains the normalized
# denominator; u_b and u_bc are not deleted or factorized.
Ftag = [Q([-3, 2, 5][h])*(t[0] == t[1]) for h, t in STATES]
f0 = cond_mean(Ftag)
ME = mean(P, list(map(abs, Ftag)))
qE = mean(P, [Q(t[0] == t[1]) for _, t in STATES])
WT = weights[0]+weights[1]
rough_count = 0
negative_rough = None
for la, lb in product(labels, repeat=2):
    b, a = la
    q, d = lb
    sa, sb = SCORE[la], SCORE[lb]
    ma, mb = MEANS[la], MEANS[lb]
    ua = cond_cum([Ftag, sa])
    ub = cond_cum([Ftag, sb])
    uab = cond_cum([Ftag, sa, sb])
    if b == 2:
        assert all(x == 0 for x in ua)
    if b == 2 or q == 2:
        assert all(x == 0 for x in uab)
    baseline = cumulant(PH, [f0, ma, mb])
    collision = cumulant(PH, [f0, cond_cum([sa, sb])]) if b == q else Q(0)
    target = baseline+collision+cumulant(PH, [ua, mb])+cumulant(PH, [ub, ma])+mean(PH, uab)
    direct = cumulant(P, [Ftag, sa, sb])
    assert direct == target == full_total_cumulance([Ftag, sa, sb])
    if direct != baseline+collision and negative_rough is None:
        negative_rough = (la, lb, direct, baseline+collision)
    rough_count += 1
assert negative_rough is not None
for colors in product(range(3), repeat=2):
    actual = latent = Q(0)
    for b, q in product(range(NB), repeat=2):
        a, d = colors
        w = weights[b]*weights[q]
        actual += w*abs(cumulant(P, [Ftag, SCORE[b, a], SCORE[q, d]]))
        latent += w*abs(cumulant(PH, [f0, MEANS[b, a], MEANS[q, d]]))
    assert actual <= latent+C*C*ME*W2+8*C*C*ME*WT*W1+4*C*C*ME*WT*WT
for labs in product(labels, repeat=3):
    fs = [Ftag, *(SCORE[l] for l in labs)]
    assert cumulant(P, fs) == full_total_cumulance(fs)
print('PASS rough-tag two-score decomposition:', rough_count, '; q_E =', qE)
print('PASS general 15-partition three-score decomposition: 729 exact cases')
print('NEGATIVE omitted rough-tag terms:', negative_rough)

# All actual ordered log-noise contacts, generated with noncommuting
# quaternion matrices, versus an independent finite-series logarithm.
contact_count = 0
negative_contact = None
for h, b, colors in product(range(3), range(NB), product(range(3), repeat=3)):
    pt = [1-PROBS[h][b], PROBS[h][b]]
    jets = []
    for t in range(2):
        Qinv = qconj(QBASE[h, b, t])
        jet = {}
        for mask in range(1, 8):
            z = (Q(1), Q(0), Q(0), Q(0))
            for i in range(3):
                if mask >> i & 1:
                    z = qmul((Q(0), *DIRS[colors[i]]), z)
            jet[mask] = C*qmul(z, Qinv)[0]
        jets.append(jet)
    mixture = {mask: sum(pt[t]*pexp(jets[t], 3).get(mask, Q(0)) for t in range(2))
               for mask in range(8)}
    logarithm = plog(mixture, 3)
    hval = {m: [jet[m] for jet in jets] for m in range(1, 8)}
    for mask in [1, 2, 4]:
        assert logarithm[mask] == mean(pt, hval[mask])
    for i, j in combinations([1, 2, 4], 2):
        actual = mean(pt, hval[i|j])+cumulant(pt, [hval[i], hval[j]])
        assert logarithm[i|j] == actual
        if actual != mean(pt, hval[i|j]) and negative_contact is None:
            negative_contact = (h, b, colors, i|j, actual, mean(pt, hval[i|j]))
    target = (mean(pt, hval[7]) + cumulant(pt, [hval[3], hval[4]])
              + cumulant(pt, [hval[5], hval[2]])
              + cumulant(pt, [hval[6], hval[1]])
              + cumulant(pt, [hval[1], hval[2], hval[4]]))
    assert logarithm[7] == target
    contact_count += 1
assert negative_contact is not None
print('PASS ordered SU(2) integrated-tag log contacts:', contact_count, 'exact jets')
print('NEGATIVE conditional-mean-only contact:', negative_contact)

# Conditional product tags do not imply that the retained means factorize.
offdiag = None
for la, lb in product(labels, repeat=2):
    if la[0] != lb[0]:
        v = cumulant(PH, [FH, MEANS[la], MEANS[lb]])
        if v:
            offdiag = (la, lb, v)
            assert cumulant(P, [F, SCORE[la], SCORE[lb]]) == v
            break
assert offdiag is not None
print('NEGATIVE discarded latent-posterior cumulant:', offdiag)
print('PASS all finite controls; not a physical gauge integration, mixing theorem, or counterexample')
