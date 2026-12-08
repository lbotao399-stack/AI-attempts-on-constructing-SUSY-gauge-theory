"""Exact finite checks for Chebyshev filtering and parallel heat-bath fibres.
All arithmetic is rational. The spin-ring Gibbs fixtures are illustrative
finite laws, not the actual Wilson gauge ensemble.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import prod
import sympy as sp

rng=Random(793306)
x=sp.Symbol('x')

def filter_polynomial(delta,L):
    # Rational Chebyshev recurrence.
    y=2*x/(1-delta)-1
    T=[sp.S.One,y]
    for j in range(1,L):
        T.append(sp.expand(2*y*T[j]-T[j-1]))
    p=sp.Poly(sp.expand(T[L]/T[L].subs(x,1)),x,domain=sp.QQ)
    B,rem=sp.div(sp.Poly(1-p.as_expr()**2,x,domain=sp.QQ),sp.Poly(1-x,x,domain=sp.QQ))
    assert rem.is_zero and p.eval(1)==1
    return p,B

def polynomial_checks():
    cases=points=0
    for d,L in product((Q(1,40),Q(1,8),Q(1,3),Q(3,5)),range(1,17)):
        p,B=filter_polynomial(d,L)
        assert p.degree()==L and B.degree()==2*L-1
        assert sp.expand(1-p.as_expr()**2-(1-x)*B.as_expr())==0
        for k in range(13):
            t=(1-d)*Q(k,12)
            bound=1/sp.chebyshevt(L,sp.Rational((1+d)/(1-d)))
            assert abs(p.eval(t))<=bound<=1
            assert 1-p.eval(t)**2>0
            assert B.eval(t)>=0
            points+=1
        cases+=1
    return cases,points

class Ring:
    def __init__(self,n,a,b):
        assert n%2==0
        self.n=n
        self.states=list(product((-1,1),repeat=n))
        self.idx={s:i for i,s in enumerate(self.states)}
        self.I=(tuple(range(0,n,2)),tuple(range(1,n,2)))
        self.weights=[a**sum(int(s[i]==s[(i+1)%n]) for i in range(n))*b**sum(int(v==1) for v in s) for s in self.states]
        z=sum(self.weights)
        self.weights=[v/z for v in self.weights]
        self.fibres=[]
        self.conditional_factors=0
        for I in self.I:
            outside=tuple(i for i in range(n) if i not in I)
            fs={}
            for i,s in enumerate(self.states):
                key=tuple(s[j] for j in outside)
                fs.setdefault(key,[]).append(i)
            self.fibres.append([(ids,sum(self.weights[i] for i in ids)) for ids in fs.values()])
            # Independent-set conditional factorization, exact on each
            # fibre with every active spin configuration.
            for ids,z in self.fibres[-1]:
                marg={j:{v:sum(self.weights[i] for i in ids if self.states[i][j]==v)/z
                         for v in (-1,1)} for j in I}
                for i in ids:
                    cond=Q(1)
                    for j in I: cond*=marg[j][self.states[i][j]]
                    assert self.weights[i]/z==cond
                    self.conditional_factors+=1
    def P(self,j,f):
        out=[Q(0)]*len(self.states)
        for ids,z in self.fibres[j]:
            v=sum(self.weights[i]*f[i] for i in ids)/z
            for i in ids:out[i]=v
        return out
    def K(self,f):
        return [(a+b)/2 for a,b in zip(self.P(0,f),self.P(1,f))]
    def ip(self,f,g):return sum(w*a*b for w,a,b in zip(self.weights,f,g))
    def sub(self,f,g):return [a-b for a,b in zip(f,g)]
    def rotate(self,f):return [f[self.idx[s[1:]+s[:1]]] for s in self.states]
    def powers(self,g,L):
        gs=[g]
        for j in range(L):gs.append(self.K(gs[-1]))
        return gs
    def depends(self,f,S):
        seen={}
        for s,v in zip(self.states,f):
            key=tuple(s[j] for j in sorted(S))
            if key in seen:
                if seen[key]!=v:return False
            else:seen[key]=v
        return True
    def expand_set(self,S):
        return S|{(i+1)%self.n for i in S}|{(i-1)%self.n for i in S}
    def dist(self,i,j):
        d=abs(i-j)
        return min(d,self.n-d)

def gibbs_checks():
    factors=projections=commute=orth=support=filtered=0
    nonzero=0
    for n,a,b in ((6,Q(2),Q(3,2)),(8,Q(2),Q(1)),
                  (10,Q(3,2),Q(5,4)),(12,Q(2),Q(3,2))):
        ring=Ring(n,a,b);M=len(ring.states);factors+=ring.conditional_factors
        for _ in range(3):
            f=[Q(rng.randrange(-5,6),3) for s in ring.states]
            g=[Q(rng.randrange(-5,6),5) for s in ring.states]
            for j in (0,1):
                Pf,Pg=ring.P(j,f),ring.P(j,g)
                assert ring.P(j,Pf)==Pf
                assert ring.ip(Pf,g)==ring.ip(f,Pg)
                assert ring.ip(f,Pf)==ring.ip(Pf,Pf)>=0
                assert ring.ip(f,ring.sub(f,Pf))==ring.ip(ring.sub(f,Pf),ring.sub(f,Pf))
                projections+=1
            assert ring.rotate(ring.K(f))==ring.K(ring.rotate(f))
            assert ring.ip(f,ring.K(g))==ring.ip(ring.K(f),g)
            assert Q(0)<=ring.ip(f,ring.K(f))<=ring.ip(f,f)
            commute+=1
        # Every local monomial pair on adjacent pairs or single sites:
        # only test disjoint active reads (not unconditional independence).
        reads=[{i} for i in range(n)]+[{i,(i+1)%n} for i in range(n)]
        mon={tuple(sorted(S)):[Q(prod(s[j] for j in S)) for s in ring.states] for S in reads}
        for j in (0,1):
            I=set(ring.I[j])
            residuals={tuple(sorted(T)):ring.sub(mon[tuple(sorted(T))],ring.P(j,mon[tuple(sorted(T))])) for T in reads}
            for S,T in product(reads,repeat=2):
                if S&T&I:continue
                f=mon[tuple(sorted(S))];g=mon[tuple(sorted(T))]
                assert ring.ip(f,residuals[tuple(sorted(T))])==0
                orth+=1
        # Systematic radius growth and exact finite-polynomial annihilation.
        g=[Q(s[0]) for s in ring.states]
        powers=ring.powers(g,4)
        S={0}
        for gs in powers:
            assert ring.depends(gs,S)
            S=ring.expand_set(S)
            support+=1
        for L in (1,2):
            for d in (Q(1,8),Q(1,3)):
                p,B=filter_polynomial(d,L)
                coeff=sp.Poly(p.as_expr()**2,x,domain=sp.QQ)
                res=[g[i]-sum(Q(coeff.nth(j))*powers[j][i] for j in range(2*L+1)) for i in range(M)]
                Bg=[sum(Q(B.nth(j))*powers[j][i] for j in range(2*L)) for i in range(M)]
                assert res==ring.sub(Bg,ring.K(Bg))
                for i in range(n):
                    f=[Q(s[i]) for s in ring.states]
                    value=ring.ip(f,res)
                    if ring.dist(0,i)>2*L:
                        assert value==0
                        filtered+=1
                    elif value:
                        nonzero+=1
    assert filtered>0 and nonzero>0
    return factors,projections,commute,orth,support,filtered,nonzero

if __name__=='__main__':
    print("Chebyshev factor polynomials, spectral interval points",polynomial_checks())
    print("conditional factor entries, projections, average symmetries, disjoint active products, support powers, distant exact filter zeros, nearby nonzero controls",gibbs_checks())
