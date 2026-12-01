"""Finite exact ring and Gaussian-moment controls, not a physical simulation."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from itertools import product

def mat(rows): return tuple(tuple(map(F,r)) for r in rows)
def eye(n): return mat([[int(i==j) for j in range(n)] for i in range(n)])
def zero(n): return mat([[0]*n for _ in range(n)])
def tr(a): return tuple(zip(*a))
def add(a,b): return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))
def scale(a,c): return tuple(tuple(x*c for x in r) for r in a)
def mul(a,b): return tuple(tuple(sum(x*y for x,y in zip(r,s)) for s in tr(b)) for r in a)
def inv(a):
    n=len(a); z=[list(r+s) for r,s in zip(a,eye(n))]
    for i in range(n):
        j=next(j for j in range(i,n) if z[j][i]); z[i],z[j]=z[j],z[i]
        p=z[i][i]; z[i]=[x/p for x in z[i]]
        for j in range(n):
            if i!=j:
                p=z[j][i]; z[j]=[x-p*y for x,y in zip(z[j],z[i])]
    return tuple(tuple(r[n:]) for r in z)

N=5
# formal series in t = 2 i tau, so every check rational.
def seriesmul(a,b,op,plus,z):
    return [sumop([op(a[j],b[k-j]) for j in range(k+1)],plus,z) for k in range(N)]
def sumop(xs,plus,z):
    for x in xs: z=plus(z,x)
    return z
def sm(a,b): return seriesmul(a,b,lambda x,y:x*y,lambda x,y:x+y,F(0))
def sa(a,b): return [x+y for x,y in zip(a,b)]
@lru_cache(None)
def wick(indices):
    if len(indices)%2:return F(0)
    if not indices:return F(1)
    return sum((indices[0]==indices[j])*wick(indices[1:j]+indices[j+1:]) for j in range(1,len(indices)))

def gaussian(indices,C):
    if not indices:return [F(1)]+[F(0)]*(N-1)
    out=[F(0)]*N
    for j in range(1,len(indices)):
        out=sa(out,sm([m[indices[0]][indices[j]] for m in C],gaussian(indices[1:j]+indices[j+1:],C)))
    return out

def pullback(indices,B):
    n=len(B[0]); out=[F(0)]*N
    for q in product(range(n),repeat=len(indices)):
        w=wick(q)
        if not w:continue
        c=[w]+[F(0)]*(N-1)
        for i,j in zip(indices,q): c=sm(c,[b[i][j] for b in B])
        out=sa(out,c)
    return out

nmat=nmom=0
for a in [F(1,5),F(2,7),F(-1,4)]:
    L=mat([[2,a,F(1,3)],[a,3,F(1,7)],[F(1,3),F(1,7),2]])
    K=inv(mul(L,L))
    for p in [(1,0,1),(0,1,0),(1,1,1)]:
      T=mat([[p[i] if i==j else 0 for j in range(3)] for i in range(3)])
      X=mul(mul(L,T),L)
      power=eye(3); S=[]; C=[]
      for k in range(N):
        S.append(scale(power,F(comb(2*k,k),4**k)))
        C.append(mul(mul(L,power),L))
        power=mul(power,X)
      B=[mul(L,s) for s in S]
      BB=seriesmul(B,[tr(b) for b in B],mul,add,zero(3))
      precision=[K,scale(T,-1)]+[zero(3)]*(N-2)
      assert BB==C
      assert seriesmul(precision,C,mul,add,zero(3))==[eye(3)]+[zero(3)]*(N-1)
      nmat+=2
      for inds in [(0,0),(0,1),(1,2),(0,0,1,2),(1,1,2,2),(0,1,2,2,1,0)]:
        assert gaussian(inds,C)==pullback(inds,B)
        nmom+=1
print(f"PASS exact formal tilted covariance {nmat}, normalized complex Wick moment {nmom}, through order {N-1}")
