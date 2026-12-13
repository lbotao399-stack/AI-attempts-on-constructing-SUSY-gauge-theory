"""Exact finite guards, not a Wilson asymptotic or a formal Markov proof."""
from fractions import Fraction as Q
from itertools import product
from random import Random

X = tuple(product(range(2), repeat=2))
rng = Random(188)

def normalize(w):
    z = sum(w.values())
    return {x: w[x] / z for x in w}

def marginal(p, h, x):
    return sum(p[z] for z in p if z[h] == x[h])

def kernel(p, h, x, y):
    return p[y] / marginal(p, h, x) if x[h] == y[h] else Q(0)

def derivative_kernel(p, d, h, x, y):
    if x[h] != y[h]:
        return Q(0), Q(0)
    q, dq = marginal(p, h, x), marginal(d, h, x)
    return p[y] / q, (d[y]*q - p[y]*dq) / q**2

def muldual(a, b):
    return a[0]*b[0], a[0]*b[1] + a[1]*b[0]

def paths(p, d, hs):
    out = {}
    for xx in product(X, repeat=1+len(hs)):
        a = (p[xx[0]], d[xx[0]])
        for h, x, y in zip(hs, xx, xx[1:]):
            a = muldual(a, derivative_kernel(p, d, h, x, y))
        out[xx] = a
    return out

def covariance(path, f, g, df, dg):
    v = dv = mf = mg = dmf = dmg = Q(0)
    for xx, (p, d) in path.items():
        x, y = xx[0], xx[-1]
        v += p*f[x]*g[y]
        dv += d*f[x]*g[y] + p*(df[x]*g[y]+f[x]*dg[y])
        mf += p*f[x]; mg += p*g[y]
        dmf += d*f[x]+p*df[x]; dmg += d*g[y]+p*dg[y]
    return v-mf*mg, dv-dmf*mg-mf*dmg

def rndvec():
    return {x: Q(rng.randrange(-7, 8), rng.randrange(1, 8)) for x in X}

slices = pchecks = jchecks = cchecks = 0
for _ in range(30):
    p, q = (normalize({x: Q(rng.randrange(1, 20)) for x in X}) for _ in range(2))
    l, r, f, g, df, dg, f2, g2, df2, dg2 = [rndvec() for _ in range(10)]
    M = max(abs(z) for v in (l, r) for z in v.values())
    B = max(abs(z) for v in (f, g, f2, g2) for z in v.values())
    C = max(abs(z) for v in (df, dg, df2, dg2) for z in v.values())
    ml = sum(p[x]*l[x] for x in X); mr = sum(q[x]*r[x] for x in X)
    d = {x: p[x]*(l[x]-ml) for x in X}
    e = {x: q[x]*(r[x]-mr) for x in X}
    delta = sum(abs(p[x]-q[x]) for x in X)
    eta = sum(q[x]*abs(l[x]-r[x]) for x in X)
    z0 = sum(q[x]*(abs(f[x]-f2[x])+abs(g[x]-g2[x])) for x in X)
    z1 = sum(q[x]*(abs(df[x]-df2[x])+abs(dg[x]-dg2[x])) for x in X)
    for h in range(2):
        assert sum(q[x]*abs(kernel(p,h,x,y)-kernel(q,h,x,y)) for x in X for y in X) <= 2*delta
        slices += 1
    for n in range(4):
        for hs in product(range(2), repeat=n):
            P, R = paths(p,d,hs), paths(q,e,hs)
            assert sum(x[0] for x in P.values()) == 1
            assert sum(x[1] for x in P.values()) == 0
            for xx, (prob, der) in P.items():
                score = l[xx[0]]-ml
                for h,x,y in zip(hs,xx,xx[1:]):
                    score += l[y]-sum(kernel(p,h,x,z)*l[z] for z in X)
                assert der == prob*score
                jchecks += 1
            assert sum(abs(P[xx][0]-R[xx][0]) for xx in P) <= (1+2*n)*delta
            budget = 4*(1+n)**2*M*delta + 2*(1+n)*eta
            assert sum(abs(P[xx][1]-R[xx][1]) for xx in P) <= budget
            pchecks += 1
            dc = covariance(P,f,g,df,dg)[1] - covariance(R,f2,g2,df2,dg2)[1]
            cov_budget = 8*(B*B*budget + B*C*(1+2*n)*delta +
                            ((1+2*n)*M*B+C)*z0 + B*z1)
            assert abs(dc) <= cov_budget
            cchecks += 1

# Microscopic sign count with direct, diagonal and two-hop affine segments.
def seam(s, N, a, step):
    if step == 0:
        return 1
    return s if (step == 1 and a % N == N-1) or (step == -1 and a % N == 0) else 1

words = winding = 0
for N in range(3, 9):
    for a in range(N):
        for n in range(6):
            for word in product((-1, 0, 1), repeat=n):
                x, sign = a, 1
                for v in word:
                    sign *= seam(-1,N,x,v); x += v
                if (x-a)%N != 0:
                    continue
                assert sign == (-1 if ((x-a)//N)%2 else 1)
                if n<N:
                    assert sign == 1
                words += 1
                winding += (x != a)
assert winding
# At t=0: common law, distinct normalized derivatives of its covariance.
p = Q(1,4)
assert p*(1-p)*(1-2*p) == Q(3,32)
print(f"{slices} conditional L1, {pchecks} path/derivative bounds, {jchecks} exact path scores, "
      f"{cchecks} moving covariances, {words} seam words ({winding} winding controls), "
      "and one zero-base-TV derivative counterexample")
