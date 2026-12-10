#!/usr/bin/env python3
"""Exact finite periodic tensor identities, not a Wilson measure simulation.

Arithmetic in Q(sqrt(2)); N=8 actual discrete sine/cosine frequencies.  Sparse
signed-permutation orbit fixtures give a real vector/tensor and covariance
with all required lattice parities.  A compact displacement-like vector is
added independently; outside its radius M is exactly minus divergence(C).
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product

@dataclass(frozen=True)
class Q:
    a: F = F(0)
    b: F = F(0)

    def __add__(self, y):
        y = q(y)
        return Q(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __sub__(self, y):
        return self + (-q(y))

    def __rsub__(self, y):
        return q(y) + (-self)

    def __mul__(self, y):
        y = q(y)
        return Q(self.a*y.a + 2*self.b*y.b, self.a*y.b + self.b*y.a)

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = q(y)
        n = y.a*y.a - 2*y.b*y.b
        assert n != 0
        return self * Q(y.a/n, -y.b/n)

    def __pow__(self, n):
        out = Q(F(1))
        for _ in range(n):
            out *= self
        return out


def q(x):
    return x if isinstance(x, Q) else Q(F(x))

Z, O, S = q(0), q(1), Q(F(0), F(1, 2))
SIN = (Z, S, O, S, Z, -S, -O, -S)
COS = (O, S, Z, -S, -O, -S, Z, S)
N = 8
KS = S
KAPPA = (O/KS)**2
DIMS = tuple(range(4))


def sin(t):
    return SIN[t % N]


def cos(t):
    return COS[t % N]


def shift(h, i, s):
    return h[:i] + ((h[i]+s) % N,) + h[i+1:]


def radius(h):
    return max(min(x, N-x) for x in h)


def cutoff(h):
    return F(1) if radius(h)<=1 else F(1, 2) if radius(h)==2 else F(0)


def near(h):
    return cutoff(h)


def far(h):
    return 1-cutoff(h)


def full(h):
    return F(1)


def orbit(out, indices, h, scale):
    """Push tensor seed by the entire hypercubic group; transform index signs."""
    for perm in permutations(DIMS):
        for signs in product((-1, 1), repeat=4):
            hp = [0]*4
            for old in DIMS:
                hp[perm[old]] = signs[old]*h[old] % N
            jp = tuple(perm[i] for i in indices)
            c = scale
            for i in indices:
                c *= signs[i]
            out[(*jp, tuple(hp))] += c


def add_cov(out, indices, h, c):
    m, n, a, b = indices
    for mi, ni in {(m,n),(n,m)}:
        for ai, bi in {(a,b),(b,a)}:
            orbit(out, (mi,ni,ai,bi), h, c)
            orbit(out, (ai,bi,mi,ni), tuple((-x)%N for x in h), c)


def add_vec(out, indices, h, c):
    n, a, b = indices
    for ai, bi in {(a,b),(b,a)}:
        orbit(out, (n,ai,bi), h, c)


def divergence(cov):
    out = defaultdict(F)
    for (m,n,a,b,h), c in cov.items():
        # M=-D_mu C, D_mu C(h)=[C(h+e)-C(h-e)]/2.
        out[(n,a,b,shift(h,m,-1))] -= F(c,2)
        out[(n,a,b,shift(h,m,+1))] += F(c,2)
    return out


def parity_checks(data, rank):
    count = 0
    for key, c in data.items():
        inds, h = key[:rank], key[rank]
        if not c:
            continue
        for l in DIMS:
            hp = h[:l]+((-h[l])%N,)+h[l+1:]
            sign = (-1)**inds.count(l)
            assert data.get((*inds,hp),0) == sign*c
            count += 1
        for i,j in ((0,1),(0,2),(0,3)):
            perm=list(DIMS); perm[i],perm[j]=perm[j],perm[i]
            ip=tuple(perm[l] for l in inds)
            hp=tuple(h[perm[l]] for l in DIMS)
            assert data.get((*ip,hp),0)==c
            count += 1
    return count


@lru_cache(None)
def four_sin(k,h):
    return sin(sum(u*x for u,x in zip(k,h)))


@lru_cache(None)
def line(k,h):
    return sum((sin(u)*sin(x)/KS for u,x in zip(k,h)),Z)


@lru_cache(None)
def rho(k,h):
    return four_sin(k,h)-line(k,h)


def coefficients(i, k, which):
    v=list(map(sin,k))
    T=[j for j in DIMS if j!=i]
    B,C=defaultdict(lambda:Z),defaultdict(lambda:Z)
    for j in T:
        B[(i,j,i)] += v[j]/KS**2
    B[(i,i,i)] -= v[i]/KS**2
    for j,a,b in product(T,repeat=3):
        C[(j,a,b)] += v[j]*v[a]*v[b]/KS**4
    for j,a in product(T,repeat=2):
        C[(a,j,i)] -= v[i]*v[j]*v[a]/KS**4
    out={}
    for key in set(B)|set(C):
        c=-KAPPA*B[key]+C[key] if which==0 else B[key]-C[key]
        if c!=Z:
            out[key]=c
    return out


def omega(data, bins, mask, kernel):
    ans=Z
    for k, gamma in bins:
        for (n,a,b,h), c in data.items():
            if c and (n,a,b) in gamma and mask(h):
                ans+=gamma[(n,a,b)]*kernel(k,h)*c*mask(h)
    return ans


def by_parts(cov,bins):
    ans=Z
    for k,gamma in bins:
        for (m,n,a,b,h), c in cov.items():
            if c and (n,a,b) in gamma:
                hp=shift(h,m,1); hm=shift(h,m,-1)
                test=(rho(k,hp)*far(hp)-rho(k,hm)*far(hm))/2
                ans+=gamma[(n,a,b)]*test*c
    return ans


def main():
    C=defaultdict(int)
    # Includes cubic-shell anisotropy, sign-changing terms and torus wrap.
    add_cov(C,(0,0,0,0),(1,2,3,0),2)
    add_cov(C,(0,1,0,1),(2,1,0,3),-3)
    add_cov(C,(0,0,1,1),(4,1,2,0),5)
    add_cov(C,(0,1,2,3),(1,2,3,1),7)
    add_cov(C,(0,0,0,1),(2,3,1,0),11)
    C={key:c for key,c in C.items() if c}
    M=divergence(C)
    contact=defaultdict(int)
    add_vec(contact,(0,0,0),(1,0,0,0),13)
    add_vec(contact,(0,0,1),(0,1,0,0),17)
    for key,c in contact.items():
        M[key]+=c
    M={key:c for key,c in M.items() if c}
    npar=parity_checks(C,4)+parity_checks(M,3)
    assert all(not far(key[-1]) for key,c in contact.items() if c)
    nc=nd=ni=0
    nontrivial=0
    for i in DIMS:
        T=[j for j in DIMS if j!=i]
        # Multiple soft transverse rosters, including zero and sign changes.
        for p in ((0,0,0),(1,0,0),(1,-1,1),(-1,1,0)):
            x=[0]*4
            for j,u in zip(T,p):
                x[j]=u
            x[i]=1
            y=x.copy();y[i]=2
            bins=[(tuple(x),coefficients(i,x,0)),(tuple(y),coefficients(i,y,1))]
            for mask in (full,near,far):
                a=omega(M,bins,mask,four_sin)
                b=omega(M,bins,mask,rho)
                assert a==b
                assert omega(M,bins,mask,line)==Z
                nc+=1
                if b!=Z:
                    nontrivial+=1
            assert omega(M,bins,far,rho)==by_parts(C,bins)
            ni+=1
            # Exact derivative for every field along a grid of fixture points.
            for k,_ in bins:
                for h in product((0,1,3,4,7),repeat=4):
                    for m in DIMS:
                        lhs=(rho(k,shift(h,m,1))-rho(k,shift(h,m,-1)))/2
                        rhs=sin(k[m])*(cos(sum(u*t for u,t in zip(k,h)))-cos(h[m]))
                        assert lhs==rhs
                        nd+=1
    # Necessary axis matching: this vector obeys reflection and last-pair
    # symmetry but omits swapped direction i↔j. Its linear lock is nonzero.
    i=0
    x=(1,1,0,0); y=(2,1,0,0)
    bins=[(x,coefficients(i,x,0)),(y,coefficients(i,y,1))]
    bad={(0,1,0,(0,1,0,0)):1,(0,0,1,(0,1,0,0)):1,
         (0,1,0,(0,7,0,0)):-1,(0,0,1,(0,7,0,0)):-1}
    assert omega(bad,bins,full,line)!=Z
    assert nontrivial>0
    print(f"PASS: {npar} exact covariance/vector parity+exchange, "
          f"{nc} invariant-mask linear cancellations ({nontrivial} nonzero remainders), "
          f"{nd} centered periodic sine derivative identities, "
          f"{ni} exact far summation-by-parts, 1 missing-axis-match veto")

if __name__=='__main__':
    main()
