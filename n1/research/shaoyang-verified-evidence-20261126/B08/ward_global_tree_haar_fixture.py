"""Exact rooted word, SU(2) normalization and N42 radii checks."""
from fractions import Fraction as F
from itertools import product,combinations

class Word:
    def __init__(self,N,w):
        self.N=N;self.w=list(w);self.pre=[[0]*4];self.used=set()
        for i in w: self.pre.append(self.advance(self.pre[-1],i))
    def advance(self,x,i):
        y=x.copy();y[i]=(y[i]+1)%self.N;return y
    def bubble(self,pos,stop):
        for j in range(pos,stop,-1):
            a,b=self.w[j-1:j+1]
            assert a!=b
            pivot=self.pre[j-1]
            label=(tuple(pivot),*sorted((a,b)))
            assert label not in self.used
            self.used.add(label)
            self.w[j-1]=b;self.w[j]=a
            self.pre[j]=self.advance(pivot,b)

def word(x):
    return [i for i,count in enumerate(x) for _ in range(count)]

def ordinary(N,x,i):
    w=Word(N,word(x)+[i]);y=x.copy();y[i]=(y[i]+1)%N
    w.bubble(len(w.w)-1,sum(x[:i+1]))
    if x[i]==N-1:
        lower=sum(x[:i])
        for t in range(N):w.bubble(lower+t,t)
        assert w.w==[i]*N+word(y)
        expect=sum(x[i+1:])+N*sum(x[:i])
    else:
        assert w.w==word(y);expect=sum(x[i+1:])
    assert len(w.used)==expect<=3*N*(N-1)
    return expect

def commutator(N,i,j):
    w=Word(N,[i]*N+[j]*N)
    for t in range(N):w.bubble(N+t,t)
    assert w.w==[j]*N+[i]*N and len(w.used)==N*N

for N in (2,3,4,5,8):
    for xyz in product(range(N),repeat=4):
        for i in range(4): ordinary(N,list(xyz),i)
    for i,j in combinations(range(4),2):commutator(N,i,j)
N=42; V=N**4; M=3*V-3; P=3*N*(N-1)
for x in product((0,1,21,41),repeat=4):
    for i in range(4):ordinary(N,list(x),i)
assert ordinary(N,[41]*4,3)==5166==P
for i,j in combinations(range(4),2):commutator(N,i,j)
assert M==9335085
L=F(M*P+6*N*N,2)
R=F(1,10**11);K=64673
eta=R/(16*2*N*N)
assert 3*K*K*R<F(1,4) and K*R<1
assert 12*eta*2*N*N==3*R/4
assert 3*M+6==9*V-3

def norm2(v):return sum(q*q for q in v)
def cross(u,v):return (u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
def mul(q,p):
    a,*v=q;b,*w=p
    return (a*b-sum(x*y for x,y in zip(v,w)),*(a*y+b*x+z for x,y,z in zip(v,w,cross(v,w))))
def inv(q):return (q[0],*(-x for x in q[1:]))
for A,B in [((F(3,5),F(4,5),0,0),(F(5,13),0,F(12,13),0)),((1,0,0,0),(F(3,5),0,0,F(4,5)))]:
    C=mul(mul(mul(A,B),inv(A)),inv(B)); d2=norm2((C[0]-1,*C[1:]))
    assert d2==4*norm2(cross(A[1:],B[1:]))
    assert 2*d2==2*(2-2*C[0]) and F(1,2)*d2==(2*d2)/4
print("PASS: all small periodic edges, 1,024 N42 edges, maximum 5166 distinct plaquettes, every N42 commutator rectangle, original action and chart inclusion")
print("N42 L_W =",L,"eta =",eta,"power exponent in kappa =",F(9*V-3,2))
