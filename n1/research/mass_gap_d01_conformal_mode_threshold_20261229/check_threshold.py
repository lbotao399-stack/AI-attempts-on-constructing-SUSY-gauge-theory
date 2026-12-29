#!/usr/bin/env python3
"""Exact and numerical checks for threshold.md and windows.md. Needs numpy only. A few seconds.

They test the algebra, the constants, the level recursion and the splits. They do not prove the
asymptotic statements and test no gauge integral.
"""
import itertools, math, random
from fractions import Fraction as Q
import numpy as np

rnd = random.Random(20261229)
count = {}


def ok(name, cond):
    if not cond:
        raise SystemExit(f"FAIL {name}")
    count[name] = count.get(name, 0) + 1


# Section 2, exact Gaussian integers: |M|^2 = 2 s^2 - 2 |Re rho|^2 <= (4/3) s^2, s = |psi|^2
def mul(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def conj(a): return (a[0], -a[1])
def eps(a, b, c): return (a-b)*(b-c)*(c-a)//2


PAULI = [[[(0, 0), (1, 0)], [(1, 0), (0, 0)]], [[(0, 0), (0, -1)], [(0, 1), (0, 0)]], [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]]]


def spin(psi):
    M = []
    for s in PAULI:
        for a in range(3):
            t = (0, 0)
            for i, j, b, c in itertools.product(range(2), range(2), range(3), range(3)):
                e = eps(a, b, c)                     # (J_a)_{bc} = -i eps_abc
                if e and s[i][j] != (0, 0):
                    z = mul(mul(conj(psi[i][b]), s[i][j]), mul((0, -e), psi[j][c]))
                    t = (t[0]+z[0], t[1]+z[1])
            ok("spin matrix real", t[1] == 0)
            M.append(t[0])
    rho = [[sum(mul(conj(psi[i][b]), psi[i][c])[0] for i in range(2)) for c in range(3)] for b in range(3)]
    return sum(x*x for x in M), sum(x*x for r in rho for x in r), sum(rho[a][a] for a in range(3))


for _ in range(300):
    psi = [[(rnd.randint(-5, 5), rnd.randint(-5, 5)) for _ in range(3)] for _ in range(2)]
    m2, r2, s = spin(psi)
    ok("spin identity", m2 == 2*s*s-2*r2)
    ok("spin bound", 3*m2 <= 4*s*s and 3*r2 >= s*s)
hedgehog = [[PAULI[a][i][0] for a in range(3)] for i in range(2)]
m2, r2, s = spin(hedgehog)
ok("spin equality", 3*m2 == 4*s*s)

# Section 3, the weight, with an explicit smooth m
t = np.linspace(0, 6, 600001)
x = np.clip(2*t-1, 0, 1)
m = x*x*(3-2*x)
mid = (t[1:]+t[:-1])/2
mm = (m[1:]+m[:-1])/2
cum = lambda y: np.concatenate([[0], np.cumsum(y*np.diff(t))])
I2, I1 = cum(mid**(-1/3)*mm**2), cum(mid**(-1/3)*mm)
u = t[1:]
chi = 2/3*u**(-2/3)*I2[1:]
Gam = (2/3)**.5*I1[1:]
ok("chi between 0 and 1", chi.min() >= 0 and chi.max() <= 1)
ok("weight vanishes below 1/2", abs(chi[u <= .5]).max() == 0 and abs(Gam[u <= .5]).max() == 0)
ok("lower bound of Gamma", (Gam >= 1.5**.5*(u**(2/3)-1)-1e-8).all() and (Gam <= 1.5**.5*u**(2/3)).all())
eta = u**(-2/3)*chi
d_eta = np.gradient(eta, u)
ok("weight identity", abs((4/3*eta+u*d_eta-2/3*u**(-2/3)*m[1:]**2)[100:-100]).max() < 1e-4)

# (6), exact, for arbitrary weights at the two ends
for _ in range(500):
    a = [(Q(rnd.randint(-9, 9), 3), Q(rnd.randint(-9, 9), 5)) for _ in range(4)]
    b = [(Q(rnd.randint(-9, 9), 7), Q(rnd.randint(-9, 9), 2)) for _ in range(4)]
    ea, eb = Q(rnd.randint(0, 9), 4), Q(rnd.randint(0, 9), 4)
    dot = lambda p, q: sum(z[0]*w[0]+z[1]*w[1] for z, w in zip(p, q))
    lhs = eb*dot(b, b)+ea*dot(a, a)-(ea+eb)*dot(a, b)
    d2 = dot(a, a)+dot(b, b)-2*dot(a, b)
    ok("two-point identity (6)", lhs == (ea+eb)/2*d2+(eb-ea)/2*(dot(b, b)-dot(a, a)))

# constants
S = 8*math.pi/6**.5
for c, val in ((8/3, 9), (3/2, 16)):
    ok("constant", abs((1.5*S/c**.5)**2-val*math.pi**2) < 1e-10)
ok("gain over #1592", abs(9/(512/81)-9/8*81/64) < 1e-14)
ok("exponents", all(Q(15, 16)*3*Q(10, 9)*j == Q(25, 8)*j > Q(31, 10)*j for j in (1, 2)) and Q(10, 9) < Q(9, 8))
# radial test: doublet zero mode of the instanton gives equality, |F| = 4 sqrt6/(1+r^2)^2
r = np.tan(np.linspace(0, math.pi/2, 200001)[1:-1])
w = np.gradient(r)*r**3*2*math.pi**2
f = 1/(1+r*r)
df = -2*r/(1+r*r)**2
F = 4*6**.5/(1+r*r)**2
ok("instanton action 16 pi^2", abs((F*F*w).sum()/(16*math.pi**2)-1) < 1e-6)
ok("equality in Sobolev", abs((df*df*w).sum()/(S*(f**4*w).sum()**.5)-1) < 1e-6)
ok("equality in the curvature bound", abs(1.5*(df*df*w).sum()/(1.5**.5*(F*f*f*w).sum())-1) < 1e-6)

# Section 6: the recursion (10) with the a priori growth bound forces m_1 <= 2 a0
for _ in range(300):
    beta, Lam, mu = 3*math.pi*rnd.uniform(.3, 1), rnd.uniform(0, 30), rnd.uniform(4, 40)
    a0 = (Lam+1)/beta
    th = beta/(4*mu**(2/3))*rnd.uniform(.05, 1)
    K = rnd.uniform(1, 50)                       # c0^{-1/2} (A/t_j)^{2/3}
    I = 2+int(math.log2(K*mu**(2/3)))
    ok("window length", 2**(I-1) > K*mu**(2/3))
    x = max(1, 2*a0)*(1+1e-9)                    # slowest growth allowed by (10)
    for i in range(1, I):
        x = beta*(x-a0)/th
    ok("low levels excluded", x > K*mu**(2*I/3))

# windows.md: every multiplicity pattern has a split as claimed
b = {1: Q(31, 10), 2: Q(31, 5)}


def splits(ms, ls):
    return itertools.product(*[[(p, m-p) for p in range(m+1) if p <= l and m-p <= l] for m, l in zip(ms, ls)])


def best(k, ms, ls, sel, zero_sel, j):
    n = k+sum(ms)
    out = []
    for sp in splits(ms, ls):
        Du, Dv = k+2*sum(p for p, _ in sp), k+2*sum(q for _, q in sp)
        tu = (zero_sel and k > 0) or any(s and p for s, (p, _) in zip(sel, sp))
        tv = (zero_sel and k > 0) or any(s and q for s, (_, q) in zip(sel, sp))
        assert Du+Dv == 2*n
        if tu and Dv <= 2: out.append((b[j]-Du)/2)
        if tu and tv: out.append((2*b[j]-2*n)/2)
    return max(out, default=None)


def patterns(n):
    for k in range(0, n+1, 2):
        def parts(t, top):
            if t == 0: yield ()
            for a in range(min(t, top), 0, -1):
                for q in parts(t-a, a): yield (a,)+q
        for ms in parts(n-k, n-k):
            for ls in itertools.product(*[range((m+1)//2, m+1) for m in ms]):
                for sel in itertools.product((0, 1), repeat=len(ms)):
                    for z in ((0, 1) if k else (0,)):
                        yield k, ms, ls, sel, z


claims = {(1, 1, 'any'): Q(11, 20), (2, 1, 'any'): Q(11, 20), (3, 2, 'any'): Q(11, 10), (3, 1, 'T'): Q(1, 10),
          (4, 2, 'any'): Q(1, 10), (5, 2, 'T'): Q(6, 5), (6, 2, 'T'): Q(1, 5)}
for (n, j, cond), e in claims.items():
    worst = None
    for k, ms, ls, sel, z in patterns(n):
        pairs = sum(m for m, s in zip(ms, sel) if s)
        if not (z or (pairs >= 2 if cond == 'T' else pairs)): continue
        v = best(k, ms, ls, sel, z, j)
        ok(f"split {2*n} slots, j={j}, {cond}", v is not None and v >= e)
        worst = v if worst is None else min(worst, v)
    ok("exponent attained", worst == e)
# the case that has no split: six slots, one selected pair, one chirality
ok("no split without T", any(best(k, ms, ls, sel, z, 1) is None or best(k, ms, ls, sel, z, 1) < 0
   for k, ms, ls, sel, z in patterns(3) if sum(m for m, s in zip(ms, sel) if s) == 1 and not z))

for key, val in count.items(): print(f"{key}: {val}")
print("PASS", sum(count.values()))
