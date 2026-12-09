"""Exact finite algebra for R96 polynomial Born extraction. No Gibbs or Ward estimate inferred."""
from fractions import Fraction as Q
from random import Random


def eye(n): return [[Q(i == j) for j in range(n)] for i in range(n)]
def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def sc(k,a): return [[k*x for x in r] for r in a]
def sub(a,b): return add(a,sc(-1,b))
def mul(a,b): return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def tr(a): return sum(r[i] for i,r in enumerate(a))
def T(a): return [list(c) for c in zip(*a)]
def inv(a):
    n=len(a); w=[list(r)+s for r,s in zip(a,eye(n))]
    for i in range(n):
        q=next(j for j in range(i,n) if w[j][i]); w[i],w[q]=w[q],w[i]
        w[i]=[x/w[i][i] for x in w[i]]
        for j in range(n):
            if j!=i: w[j]=[x-w[j][i]*y for x,y in zip(w[j],w[i])]
    return [r[n:] for r in w]

def run_filters():
    rng=Random(9603); cases=0; checks=0
    for n in range(2,10):
        I=eye(n)
        for rep in range(8):
            # Strictly diagonally dominant real symmetric path kernel with both signs.
            H=[[Q(((-1)**i)*(3+rng.randrange(2)) if i==j else 0) for j in range(n)] for i in range(n)]
            for i in range(n-1): H[i][i+1]=H[i+1][i]=Q(rng.randrange(-2,3),3)
            G=inv(H); C=Q(8); M=sub(I,sc(1/C**2,mul(H,H)))
            # Off-diagonal entries of O intentionally do not commute with site blocks.
            Y=[[Q(rng.randrange(-4,5),3) for _ in range(3)] for _ in range(n)]
            O=[[Q(rng.randrange(-3,4),2) for _ in range(3)] for _ in range(3)]
            f=sc(0,H); P=I
            for J in range(1,7):
                f=add(f,sc(1/C**2,mul(H,P))); P=mul(P,M); tail=mul(P,G)
                assert add(f,tail)==G
                assert tr(mul(mul(mul(T(Y),G),Y),O))==tr(mul(mul(mul(T(Y),f),Y),O))+tr(mul(mul(mul(T(Y),tail),Y),O))
                for i in range(n):
                    for j in range(n):
                        if abs(i-j)>2*J-1: assert f[i][j]==0; checks+=1
                cases+=1
    return cases,checks

def run_addback():
    rng=Random(303); count=0
    for n in range(2,40):
        w=[Q(rng.randrange(1,8)) for _ in range(n)]; w=[x/sum(w) for x in w]
        def mark(): return [Q(rng.randrange(-11,12),5) for _ in w]
        def cov(a,b): return sum(x*y*z for x,y,z in zip(a,b,w))-sum(x*z for x,z in zip(a,w))*sum(y*z for y,z in zip(b,w))
        for _ in range(9):
            q1,q2,s1,s2=mark(),mark(),mark(),mark()
            r1=[q-s for q,s in zip(q1,s1)]; r2=[q-s for q,s in zip(q2,s2)]
            assert cov(q1,q2)-cov(r1,r2)==cov(q1,s2)+cov(s1,q2)-cov(s1,s2)
            count+=1
    return count

def powers():
    j=Q(1,80); r=Q(1,5); d=Q(1,8)
    assert -d+Q(5,2)*j==-Q(3,32)
    assert j/2-r/2==-Q(3,32)
    assert j/2+2*r-Q(1,2)==-Q(3,32)
    assert 0<j<r<Q(1,4)

if __name__=='__main__':
    c,s=run_filters(); b=run_addback(); powers()
    print(f'{c} exact signed-spectrum matrix identities; {s} finite-propagation zero checks; {b} exact probability-covariance addbacks; 4 rational power checks: PASS')
