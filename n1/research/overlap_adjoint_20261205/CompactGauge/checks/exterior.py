"""Exact subset-centered identity, local lift, flat count and two-copy test."""
from fractions import Fraction as Q
from itertools import product, combinations, permutations
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import add, ident, kron, mul, parity, scale, tr, pf, sub
from finite import exterior


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def vector(m,x):
    return [dot(r,x) for r in m]


def plus(x,y):
    return [a+b for a,b in zip(x,y)]


def split():
    # Hard vector, square rows, signs, scaled output face entries.
    rows = [[1,-2,0],[0,1,1],[-2,0,-1],[0,1,-1]]
    s = [Q(3,2),Q(-5,6),0,Q(7,4)]
    phi = [Q(2,7),-1,Q(9,5)]
    fixtures = [Q(6,7), Q(0), Q(89,11), Q(5,3)]
    tau=Q(1,7)
    i=ident(3)
    m=36
    def gauge(active):
        return add(scale(i,2*tau),*[mul(tr([r]),[r]) for j,r in enumerate(rows) if active[j]])
    k=gauge([True]*4)
    base=add(i,scale(k,Q(-1,m)))
    seen=0
    for flags in product([False,True],repeat=4):
        active=[not f for f in flags]
        subset=gauge(active)
        a=add(i,scale(subset,Q(-1,m)))
        lf=[sum(r[p]*s[j] for j,r in enumerate(rows) if active[j]) for p in range(3)]
        t=scale(i,0)
        y=[0]*3
        power=subpower=i
        for j in range(5):
            t=add(t,scale(power,Q(comb(2*j,j),6*4**j)))
            power=mul(power,base)
            y=plus(y,[-Q(v,m) for v in vector(subpower,lf)])
            subpower=mul(subpower,a)
            ell=plus(vector(subset,y),lf)
            assert ell==vector(subpower,lf)
            u=vector(t,phi)
            e=add(mul(t,k,t),scale(i,-1))
            w=plus(y,u)
            actual=tau*dot(w,w)+sum(fixtures)
            extracted=tau*dot(y,y)+sum((dot(r,y)+s[q])**2/2
                                        for q,r in enumerate(rows) if active[q])
            costs=[(dot(r,w)+s[q])**2/2 if active[q] else dot(r,u)**2/2
                   for q,r in enumerate(rows)]
            log_rel=sum(b-c for b,c in zip(costs,fixtures))-dot(ell,u)-dot(phi,vector(e,phi))/2
            assert -actual == -extracted-dot(phi,phi)/2+log_rel
            seen+=1
    assert seen==80


def lifted():
    ratio=Q(97,98)/Q(199,200)
    assert ratio==Q(9700,9751) and ratio**4097/(1-ratio)<Q(1,1000)
    assert 30*Q(1,10**6)+Q(1,2)*Q(102,1000)**2<Q(6,1000)
    assert Q(1,2)*(Q(98,300)-Q(1,100))**2 > Q(6,1000)+Q(14,400)
    # Bound arcsin(9/10) by a rational sine lower polynomial at 9/8.
    x=Q(9,8)
    assert x-x**3/6+x**5/120-x**7/5040>Q(9,10)
    # Independent compensated and uncompensated skew integrals, through the kernel.
    j = [[0,1],[-1,0]]
    for vals in [(0,0,0),(1,0,0),(0,2,3),(2,1,4)]:
        a=kron([[int(k==l)*vals[k] for l in range(3)] for k in range(3)],j)
        correction = kron(ident(3),j)
        b=add(a,correction)
        direct=exterior(a,ident(6))
        verified={}
        for size in range(4):
            for slots in combinations(range(3),size):
                omit={2*k+p for k in slots for p in (0,1)}
                rest=[k for k in range(6) if k not in omit]
                for word,value in exterior(sub(b,rest,rest),sub(ident(6),range(6),rest)).items():
                    verified[word]=verified.get(word,0)+(-1)**size*value
        assert {k:v for k,v in verified.items() if v}==direct


def copies():
    def matrix(seed):
        return [[(j-i)**3*(i+j+seed)**2 + (i-j)*seed**3
                 for j in range(8)] for i in range(8)]
    values=list(map(matrix,range(5)))
    for weights in [(1,2,0,4,7),(0,0,0,0,0),(0,0,0,2,0)]:
        body=sum(weights)
        def integral(function):
            return sum(w*function(x) for x,w in zip(values,weights))
        def quadratic(i,j):
            return integral(lambda m:m[i][j])
        for r in combinations(range(8),4):
            a,b,c,d=r
            target=body*integral(lambda m:pf(sub(m,r,r)))
            marks=0
            for j,k,l in [(b,c,d),(c,b,d),(d,b,c)]:
                sign=parity((j,k,l))
                target-=sign*quadratic(a,j)*quadratic(k,l)
                marks+=sign*integral(lambda x:integral(
                    lambda z:(x[a][j]-z[a][j])*(x[k][l]-z[k][l])))
            assert 2*target==marks


def finite_group():
    elements=list(permutations(range(3)))
    def commute(x,y):
        return all(x[y[k]]==y[x[k]] for k in range(3))
    count=sum(all(commute(x,y) for x,y in combinations(t,2))
              for t in product(elements,repeat=4))
    assert count==126
    for b in (3,9):
        assert max(sum((b-1) for j in range(4) if j!=i)*b for i in range(4))<=216
        n=16
        v=n*b**4
        assert -3*(b**4-1)*n-3*n-1==-3*v-1
    assert 3*(9**4-1)==3*(3**4-1)*(1+3**4)


if __name__=='__main__':
    split()
    lifted()
    copies()
    finite_group()
    print('80 subset-centered identities, compensated wedges, 210 two-copy minors, S3 flat count passed')
