"""Exact interpolation, both matched coefficients and the joint density."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial as fact, prod


def weights(n):
    return [prod(Q(i*i+1, i*i-j*j) for i in range(n+1) if i != j)
            for j in range(n+1)]


def tests():
    ncases = 0
    for n in range(1, 21):
        ws = weights(n)
        assert sum(ws) == 1 and sum(map(abs, ws)) <= 40
        for j in range(1, n+1):
            assert ws[j] == ((-1)**j * ws[0] *
                             Q(2 * fact(n)**2, (j*j+1)*fact(n-j)*fact(n+j)))
        for base in (1, 7, 23):
            ms = [base*(1+j*j) for j in range(n+1)]
            for a in range(n+1):
                for b in range(n+1-a):
                    value = sum(w*comb(m, a)*comb(m, b) for w, m in zip(ws,ms))
                    assert value == int(a == b == 0)
                    ncases += 1
    print("Raw design interpolation binomial pairs", ncases)


def independent():
    # The likelihoods are not equal and the scores and readings are correlated.
    # Each density times raw moment depends on at most two coordinates.
    d = 17
    xs = list(product(range(2),repeat=2))
    denom = [sum((1+v[0]+r+v[1]*r) for v in xs) for r in (0,1)]
    w = [[Q(1+v[0]+r+v[1]*r,denom[r]) for v in xs] for r in (0,1)]
    p = weights(4)
    def pair(m, cut):
        moments = [Q(0)] * 7
        for a,b in product(range(4), repeat=2):
            # Last 15 bits are independent fair on both sides.
            common = sum(i==j for i,j in zip(xs[a],xs[b]))
            bias = Q(sum(comb(common,z)*2**z*comb(15,m-z)
                         for z in range(min(m,common)+1)),comb(d,m))
            mass = w[0][a] * w[1][b] * bias
            rows = [[min(cut,Q(k,8)) for k in q]
                    for q in ((8,3*a,2),(4,b,7-b))]
            y,z = map(sum, rows)
            h,k = [sum(v*v for v in row) for row in rows]
            moments = [c + mass * v for c,v in zip(moments,[1,y,z,y*y,z*z,h,k])]
        m0,y,z,yy,zz,h,k = moments
        return [m0,m0*m0,y-z,((zz-yy+h-k)*m0-z*z+y*y)/2]
    for cut in [Q(i,16) for i in range(17)]:
        val = pair(0,cut)
        observed = [pair(j*j+1,cut) for j in range(5)]
        for i in range(4):
            assert sum(w*r[i] for w,r in zip(p,observed)) == val[i]
    assert pair(17,Q(1))[0] != 1
    print("Two unequal matched laws, exact readings", 17*4)


def density():
    count = 0
    for q in (2,4,16):
        for d in range(1,12):
            for z in range(d+1):
                zs = [q-1]*z+[-1]*(d-z)
                assert all(u*u==(q-2)*u+q-1 for u in zs)
                poly = [Q(sum(prod(t) for t in combinations(zs,j)),comb(d,j))
                        for j in range(d+1)]
                for m in range(d+1):
                    assert sum(comb(m,j)*poly[j] for j in range(m+1)) == Q(q**m*comb(z,m),comb(d,m))
                    count += 1
    print("Joint rank density and repeated-label cases", count)


tests()
independent()
density()
