"""Exact finite algebra regression; no repo or Lean score claimed."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
rng=Random(3906)

def add(*xs):
    z={}
    for x in xs:
        for p,c in x.items(): z[p]=z.get(p,F(0))+c
    return {p:c for p,c in z.items() if c}
def scl(a,x):return {p:a*c for p,c in x.items() if a*c}
def mul(x,y):
    z={}
    for p,c in x.items():
      for q,d in y.items():
        if p&q:continue
        sign=(-1)**sum((q&((1<<i)-1)).bit_count() for i in bits(p))
        z[p|q]=z.get(p|q,F(0))+sign*c*d
    return {p:c for p,c in z.items() if c}
def bits(p):return [i for i in range(p.bit_length()) if p>>i&1]
one={0:F(1)}
def g(i):return {1<<i:F(1)}
def pf(S,I):
    if not I:return F(1)
    if len(I)%2:return F(0)
    return sum((-1)**(j+1)*S[I[0]][I[j]]*pf(S,I[1:j]+I[j+1:]) for j in range(1,len(I)))
def wick(S,p):
    n=len(S);z={}
    for mask,c in p.items():
      L=bits(mask); fields=[i for i in L if i<n]
      for k in range(0,len(fields)+1,2):
        for J in combinations(fields,k):
            cov=pf(S,list(J))
            if not cov:continue
            H=sum(1<<i for i in J)
            # Move chosen noise slots to the right of remaining letters.
            sign=(-1)**sum(i<j for i in J for j in L if j not in J)
            z=add(z,{mask^H:c*sign*cov})
    return z
def subst(A,p,ntags=0):
    m,n=len(A),len(A[0]);z={}
    for mask,c in p.items():
        q={0:c}
        for i in bits(mask):
            row=add(*[scl(A[i][j],g(j)) for j in range(n)]) if i<m else g(n+i-m)
            q=mul(q,row)
        z=add(z,q)
    return z
def madd(A,B):return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]
def scale(c,A):return [[c*a for a in row] for row in A]
def mt(A):return list(map(list,zip(*A)))
def mm(A,B):return [[sum(a*b for a,b in zip(x,y))for y in mt(B)]for x in A]
def push(A,S):return mm(mm(A,S),mt(A))
def skew(n):
    A=[[F(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
      for j in range(i+1,n):
        A[i][j]=F(rng.randint(-3,3),rng.randint(1,4));A[j][i]=-A[i][j]
    return A
def basis(n):return [{1<<i:F(1)} for i in range(n)] # unused
def monomials(n):return [{mask:F(1)} for mask in range(1<<n)]
def gaussian(M,offset=0):
    n=len(M)
    return {sum(1<<(offset+i) for i in I):v for k in range(0,n+1,2) for I in combinations(range(n),k) if (v:=pf(M,list(I)))}
def integral(p,inds):
    mask=sum(1<<i for i in inds);out={}
    for P,c in p.items():
        if P&mask==mask:
            Q=P^mask;sign=(-1)**sum(i<j for i in inds for j in bits(Q))
            out=add(out,{Q:c*sign})
    return out
# All polynomial monomials, including two nondestructive odd tags.
count=0
for n in [2,3,4]:
  S,T=skew(n),skew(n)
  for p in monomials(n+2):
    assert wick(S,wick(T,p))==wick(madd(S,T),p)
    assert wick(S,wick(scale(-1,S),p))==p
    count+=2
  A=[[F(rng.randint(-2,2),3)for _ in range(n)]for _ in range(3)]
  for p in monomials(5):
    assert wick(S,subst(A,p,2))==subst(A,wick(push(A,S),p),2)
    count+=1
# Direct positive and negative Gaussian Berezin and contact inverse through singular physical density.
for d in [F(0),F(2,3), F(-3,4)]:
  # two-component C=[[0,1],[-1,0]], negative noise cov -1; positive cov 1/3
  # linear mean take t=1/2 rational; no unit normalization assumption needed.
  raw={0:F(1),3:d}; Sm=[[F(0),F(-1)],[F(1),F(0)]]
  Sp=[[F(0),F(1,3)],[F(-1,3),F(0)]]
  A=[[F(1,2),F(0)],[F(0),F(1,2)]]
  # actual polynomial integration over raw λ with final coefficient.
  def L(p):return integral(mul(raw,p),[0,1])
  def centered(p):return L(wick(Sm,p))
  for p in monomials(4):
    phys=L(subst(A,wick(Sp,p),2))
    corrected=centered(subst(A,wick(madd(Sp,scale(-1,push(A,Sm))),p),2))
    assert phys==corrected
    assert L(p)==centered(wick(scale(-1,Sm),p))
    count+=2
# A full joint history, λ, χ1, χ2, with independent two-dimensional noises
# means rational 1/2 then 2/3; all 2^8 basis monomials of 6 fields + 2 tags.
I=[[F(1),F(0)],[F(0),F(1)]]
B=[[F(1,2),F(0)],[F(0),F(1,2)]]
D=[[F(2,3),F(0)],[F(0),F(2,3)]]
N1=[[F(0),F(1,3)],[F(-1,3),F(0)]]
N2=[[F(0),F(2,5)],[F(-2,5),F(0)]]
Z=[[F(0),F(0)],[F(0),F(0)]]
A=I+B+mm(D,B)
M=[Z[i]+Z[i] for i in range(2)]+[I[i]+Z[i] for i in range(2)]+[D[i]+I[i] for i in range(2)]
S=push(M,[N1[i]+Z[i] for i in range(2)]+[Z[i]+N2[i] for i in range(2)])
# independent Gaussian moments direct e^(M1 ξ1 ξ2) and e^(M2 ζ1 ζ2); normalized.
# variables: raw0,1; noises2,3,4,5; spectators6,7
joint=[A[i]+M[i] for i in range(6)]
gauss=mul(gaussian([[F(0),F(3)],[F(-3),F(0)]],2),gaussian([[F(0),F(5,2)],[F(-5,2),F(0)]],4))
for p in monomials(8):
    direct=scl(F(2,15),integral(mul(gauss,subst(joint,p,2)),[2,3,4,5]))
    reduced=subst(A,wick(S,p),2)
    # reduced tags are positions 2,3, not 6,7
    renamed={sum(1<<(i+4 if i>=2 else i) for i in bits(k)):v for k,v in reduced.items()}
    assert direct==renamed,(p,direct,renamed)
    count+=1
# Characteristic / pair sign, midpoint cov and endpoint covariance witness.
assert S[2][3]==F(1,3)
assert S[2][5]==F(2,9)
assert S[4][5]==F(4,27)+F(2,5)
print(f'PASS {count} all-monomial assertions: Wick addition/inverse, rectangular equivariance, singular raw/noise chart bridge, fully marked two-step Berezin joint law.')
