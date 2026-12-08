"""Exact finite controls: Chebyshev compression and heat-bath spectral algebra.
The spin fixtures below are not Wilson gauge ensembles. They only test
the orthogonal projection and finite Fourier/spectral identities.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb
from random import Random
import sympy as sp

rng=Random(783306)

def cheb():
    x=sp.Symbol('x')
    T=[sp.S.One,x]
    for k in range(1,16):
        T.append(sp.expand(2*x*T[k]-T[k-1]))
    polys=weights=tv=0
    for j in range(17):
        w=[Q(comb(2*j,j),4**j)]+[Q(2*comb(2*j,j+k),4**j) for k in range(1,j+1)]
        assert all(a>0 for a in w) and sum(w)==1
        assert sp.expand(sum(w[k]*T[k] for k in range(j+1))-((1+x)/2)**j)==0
        polys+=1
        weights+=len(w)
    for j in range(65):
        w=[Q(comb(2*j,j),4**j)]+[Q(2*comb(2*j,j+k),4**j) for k in range(1,j+1)]
        assert sum(w)==1 and sum(k*k*a for k,a in enumerate(w))==Q(j,2)
        for R in range(j+1):
            assert sum(w[R+1:])<=Q(j,2*(R+1)**2)
            tv+=1
    return polys,weights,tv

def conditional_fibres():
    # Strictly positive translation-invariant NONproduct spin laws.
    proj=energy=commute=0
    for n in (3,4,5):
        states=list(product((-1,1),repeat=n)); M=len(states)
        idx={s:i for i,s in enumerate(states)}
        U=sp.zeros(M)
        for i,s in enumerate(states): U[i,idx[s[1:]+s[:1]]]=1
        for a,b in product((Q(1),Q(2),Q(3,5)),(Q(1),Q(5,3))):
            w=[a**sum(int(s[i]==s[(i+1)%n]) for i in range(n))*b**sum(int(v==1) for v in s) for s in states]
            w=[sp.Rational(v/sum(w)) for v in w]
            W=sp.diag(*w)
            L=sp.zeros(M)
            Ps=[]
            for j in range(n):
                P=sp.zeros(M)
                for i,s in enumerate(states):
                    t=s[:j]+(-s[j],)+s[j+1:]
                    h=idx[t]
                    P[i,i]=w[i]/(w[i]+w[h]);P[i,h]=w[h]/(w[i]+w[h])
                assert P*P==P and P.T*W==W*P
                assert P*sp.ones(M,1)==sp.ones(M,1)
                Ps.append(P);L+=sp.eye(M)-P
                proj+=1
            assert U*L==L*U
            commute+=1
            for _ in range(6):
                f=sp.Matrix([sp.Rational(rng.randrange(-8,9),3) for s in states])
                mean=(sp.ones(1,M)*W*f)[0]
                centered=f-mean*sp.ones(M,1)
                left=(centered.T*W*L*centered)[0]
                right=sum(((f-P*f).T*W*(f-P*f))[0] for P in Ps)
                assert left==right>=0
                energy+=1
    return proj,commute,energy

def spectral_fourier():
    # Uniform four-spin heat bath: Walsh functions diagonalize L, with
    # eigenvalue the subset size. Translation commutes with L.
    n=4
    states=list(product((-1,1),repeat=n)); M=len(states)
    masks=[S for k in range(n+1) for S in combinations(range(n),k)]
    idx={s:i for i,s in enumerate(states)}
    chars={S:[sp.prod(s[i] for i in S) for s in states] for S in masks}
    def ip(f,g): return sp.expand(sum(sp.conjugate(x)*y for x,y in zip(f,g))/M)
    def shift(f,h): return [f[idx[s[h:]+s[:h]]] for s in states]
    counts=splits=0
    for _ in range(30):
        f=[sp.Rational(rng.randrange(-8,9),3) for s in states]
        f=[v-sum(f)/M for v in f]
        assert sum(f)==0
        for k in range(n):
            phase=[sp.I**(-k*h) for h in range(n)]
            fhat=[sp.expand(sum(phase[h]*shift(f,h)[i] for h in range(n))) for i in range(M)]
            c={S:ip(chars[S],fhat) for S in masks}
            E=[sp.simplify(sum(c[S]*sp.conjugate(c[S]) for S in masks if len(S)==j)/n) for j in range(n+1)]
            assert all(v>=0 for v in E) and E[0]==0
            C=sp.simplify(sum(phase[h]*ip(f,shift(f,h)) for h in range(n)))
            assert C==sum(E)
            for r in (Q(0),Q(1,5),Q(3,4),Q(1)):
                a=[r**j for j in range(n+1)]
                Ct=sum(a[j]*E[j] for j in range(n+1))
                assert 0<=Ct<=C and C-Ct==sum((1-a[j])*E[j] for j in range(n+1))
                # direct attenuated covariance on each translate
                fcoef={S:ip(chars[S],f) for S in masks}
                ft=[sum(a[len(S)]*fcoef[S]*chars[S][i] for S in masks) for i in range(M)]
                direct=sp.simplify(sum(phase[h]*ip(f,shift(ft,h)) for h in range(n)))
                assert direct==Ct
                counts+=1
                for J in range(n+1):
                    lo=sum((1-a[j])*E[j] for j in range(J+1))
                    hi=sum((1-a[j])*E[j] for j in range(J+1,n+1))
                    assert lo+hi==C-Ct and lo>=0 and hi>=0
                    assert lo<=(1-a[J])*sum(E[:J+1])
                    assert hi<=sum(E[J+1:])
                    splits+=1
    return counts,splits

if __name__=='__main__':
    print("Chebyshev polynomials, weights, moment-tail inequalities",cheb())
    print("conditional projections, translation commutation, Dirichlet energies",conditional_fibres())
    print("Fourier spectral cutoffs, low/high splits",spectral_fourier())
