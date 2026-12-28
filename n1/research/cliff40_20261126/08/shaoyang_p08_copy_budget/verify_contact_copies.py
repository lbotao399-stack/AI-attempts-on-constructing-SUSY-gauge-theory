"""Exact twelve-source algebra controls; no physical lattice integration.

The charge matrix is the original C=sigma_1 tensor epsilon, repeated over
all three colors. The rational test operators are auxiliary Majorana
matrices, not a Wilson lattice trajectory. Every eta generator and the
fully saturated eta^12 coefficient are retained in this finite control.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial

DIM = 12


def matadd(a, b):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(a, s):
    return [[s * x for x in row] for row in a]


def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def tr(a):
    return sum(a[i][i] for i in range(len(a)))


def transpose(a):
    return list(map(list, zip(*a)))


def exterior_add(a, b):
    out = dict(a)
    for mask, c in b.items():
        out[mask] = out.get(mask, F(0)) + c
    return {mask: c for mask, c in out.items() if c}


def exterior_scale(a, s):
    return {mask: c * s for mask, c in a.items() if c * s}


def wedge(a, b):
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            if ma & mb:
                continue
            inv = sum((mb & ((1 << i) - 1)).bit_count()
                      for i in range(DIM) if ma & (1 << i))
            mask = ma | mb
            out[mask] = out.get(mask, F(0)) + (-1)**inv * ca * cb
    return {mask: c for mask, c in out.items() if c}


def power(a, n):
    out = {0: F(1)}
    for _ in range(n):
        out = wedge(out, a)
    return out


def project2(a):
    return {mask: c for mask, c in a.items() if mask.bit_count() == 2}


def average(values, probabilities):
    out = {}
    for v, p in zip(values, probabilities):
        out = exterior_add(out, exterior_scale(v, p))
    return out


def series_mul(a, b):
    n = len(a)
    return [sum(a[j] * b[i-j] for j in range(i+1)) for i in range(n)]


def series_inv(a):
    out = [1 / a[0]] + [F(0)] * (len(a)-1)
    for i in range(1, len(a)):
        out[i] = -sum(a[j] * out[i-j] for j in range(1, i+1)) / a[0]
    return out


identity = [[F(i == j) for j in range(DIM)] for i in range(DIM)]
# C_spin = sigma_1 tensor epsilon, exactly the inherited spin convention.
c4 = [[0, 0, 0, 1], [0, 0, -1, 0],
      [0, 1, 0, 0], [-1, 0, 0, 0]]
k4 = [[0, 1, 0, 0], [-1, 0, 0, 0],
      [0, 0, 0, -1], [0, 0, 1, 0]]
c = [[F(c4[i%4][j%4] if i//4 == j//4 else 0)
      for j in range(DIM)] for i in range(DIM)]
k = [[F(k4[i%4][j%4] if i//4 == j//4 else 0)
      for j in range(DIM)] for i in range(DIM)]
assert mul(c, c) == scale(identity, -1)
assert mul(k, k) == scale(identity, -1)
assert matadd(mul(c, k), mul(k, c)) == scale(identity, 0)

parameters = [(F(1), F(0)), (F(2), F(1)), (F(3, 2), F(-2)),
              (F(4), F(-1, 2)), (F(5, 3), F(3, 2))]
rho = F(2, 3)
polynomials = []
inverses = []
checks = 3
for alpha, s in parameters:
    m = matadd(scale(identity, alpha), scale(k, s))
    g = scale(matadd(scale(identity, alpha), scale(k, -s)),
              1 / (alpha**2+s**2))
    t = mul(g, scale(c, -1))
    assert mul(m, g) == identity
    assert transpose(mul(c, m)) == scale(mul(c, m), -1)
    assert transpose(t) == scale(t, -1)
    reg = scale(matadd(g, transpose(g)), F(1, 2))
    assert reg == scale(identity, alpha / (alpha**2+s**2))
    assert reg == mul(mul(transpose(g), scale(identity, alpha)), g)
    q = {(1 << i) | (1 << j): -t[i][j]
         for i in range(DIM) for j in range(i+1, DIM) if t[i][j]}
    r, term = {0: F(1)}, {0: F(1)}
    for degree in range(1, DIM//2+1):
        term = wedge(term, q)
        r = exterior_add(r, exterior_scale(term, F(1, factorial(degree))))
    assert (1 << DIM)-1 in r  # the fully saturated physical source label
    assert all(any(mask & (1 << i) for mask in r) for i in range(DIM))
    polynomials.append(r)
    inverses.append(g)
    checks += 5

weights = [F(1)*2*F(1,2), F(3)*5*F(3,4), F(2)*1*F(2,5),
           F(7)*3*F(7,8), F(4)*4*F(1,3)]
z = sum(weights)
probabilities = [w/z for w in weights]
event = {1, 3}
p = sum(probabilities[i] for i in event)
masked = [r if i in event else {} for i, r in enumerate(polynomials)]
a = average(masked, probabilities)
b = project2(a)
assert a[0] == p
assert 0 < p < 1
checks += 2

for n in range(1, 7):
    common = average([power(r, n) if i in event else {}
                      for i, r in enumerate(polynomials)], probabilities)
    integrated = power(a, n)
    assert project2(common) == exterior_scale(b, n)
    assert project2(integrated) == exterior_scale(b, n*p**(n-1))
    assert common[0] == p
    assert integrated[0] == p**n
    if n > 1:
        assert project2(common) != project2(integrated)
    checks += 4 + int(n > 1)

gamma = min(alpha for alpha, _ in parameters)
k2max = max(alpha**2+s**2 for alpha, s in parameters)
gavg = scale(identity, 0)
for i in event:
    gavg = matadd(gavg, scale(inverses[i], probabilities[i]))
norm_b = rho**2 * sum(abs(x) for x in b.values())
assert norm_b >= F(DIM,2)*rho**2*gamma/k2max*p
assert tr(gavg) >= DIM*gamma/k2max*p
assert abs(tr(gavg)) <= 2*norm_b/rho**2
assert F(486*108, 973**2) == F(52488, 946729) > F(1,20)
checks += 4

# The normalizations below are exact formal t-series, through degree 16.
order = 16
exp_t = [F(1, factorial(n)) for n in range(order+1)]
exp_pt = [p**n/F(factorial(n)) for n in range(order+1)]
body_same = [F(1)] + [p*exp_t[n] for n in range(1, order+1)]
quad_same = [F(0)] + [F(n)*exp_t[n] for n in range(1, order+1)]
quad_int = [F(0)] + [F(n)*p**(n-1)/F(factorial(n))
                    for n in range(1, order+1)]
normalized_same = series_mul(quad_same, series_inv(body_same))
normalized_int = series_mul(quad_int, series_inv(exp_pt))
assert normalized_int == [F(0), F(1)] + [F(0)]*(order-1)
rhs_numerator = [F(0), F(0)] + [(1-p)*exp_t[n-1]
                               for n in range(2, order+1)]
rhs = series_mul(rhs_numerator, series_inv(body_same))
assert [x-y for x,y in zip(normalized_same, normalized_int)] == rhs
assert normalized_same != quad_same  # source-zero denominator is necessary
checks += 3

# Negative control: omit the physical denominator in the event/source average.
wrong_a = average(masked, weights)
assert wrong_a != a
assert project2(wrong_a) == exterior_scale(b, z)
checks += 2

# Sharp upper from source-weighted tail: exact finite optimization over tilts.
xs = [F(0), F(0), F(1), F(3), F(5), F(12)]
ps = [F(n, 21) for n in [1, 2, 3, 4, 5, 6]]
ex = sum(x*pi for x, pi in zip(xs, ps))
ex2 = sum(x*x*pi for x, pi in zip(xs, ps))
tilt_cases = 0
for ratio in [F(1), F(2), F(5), F(973)]:
    candidates = []
    for mask in range(1 << len(xs)):
        high = [i for i in range(len(xs)) if mask & (1 << i)]
        ph = sum(ps[i] for i in high)
        xh = sum(ps[i]*xs[i] for i in high)
        u = (ex+(ratio-1)*xh)/(1+(ratio-1)*ph)
        if all((xs[i] > u) == (i in high) for i in range(len(xs))):
            candidates.append(u)
    assert len(candidates) == 1
    u = candidates[0]
    assert u == ex+(ratio-1)*sum(pi*max(x-u, F(0))
                              for x, pi in zip(xs, ps))
    assert ex <= u <= ratio*ex
    max_value = F(0)
    for tilt in product([F(1), (1+ratio)/2, ratio], repeat=len(xs)):
        mean = sum(pi*w for pi,w in zip(ps,tilt))
        value = sum(pi*w*x for pi,w,x in zip(ps,tilt,xs))/mean
        assert value <= u
        assert value**2 <= (ratio+1)**2/(4*ratio)*ex2
        max_value = max(max_value, value)
        tilt_cases += 1
    assert max_value == u
    checks += 4

# Exact event upper/lower and their extremizing two-level physical-weight proxies.
for ratio in [F(1), F(2), F(5), F(973)]:
    for p0 in [F(0), F(1,1000), F(1,3), F(2,3), F(1)]:
        upper = ratio*p0/(1+(ratio-1)*p0)
        lower = p0/(ratio-(ratio-1)*p0)
        assert upper == ratio*p0/(ratio*p0+1-p0)
        assert lower == p0/(p0+ratio*(1-p0))
        checks += 2

print(f'PASS: {checks} structural/contact/copy checks; '
      f'{tilt_cases} exact source-weighted tilt cases')
print('PASS: all twelve original eta labels and the eta^12 saturation coefficient')
print(f'Exact event p={p}; physical budget constant b=52488/946729 > 1/20')
print('Negative controls: omitted posterior denominator; copy/integral exchange; '
      'omitted source-zero copy denominator')
print('Scope: finite even algebra and optimization controls; no physical lattice '
      'integration, all-scale or signed-body claim')
