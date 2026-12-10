"""Exact two-time AP adjoint factorization, ordered Newton remainder, Wilson tilt.
No transfer eigenvalue or infrared conclusion is inferred from finite tests."""
from fractions import Fraction as F
from itertools import combinations, product
import random
r=random.Random(119623)
one=(F(1),F(0),F(0),F(0)); unit=lambda i: tuple(F(j==i) for j in range(4))
def qc(q):return (q[0],)+tuple(-u for u in q[1:])
def qm(q,s):
 a,b,c,d=q; e,f,g,h=s
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def qp(a): # rational stereographic unit quaternions
 n=sum(i*i for i in a)
 return (F(1-n,1+n),)+tuple(F(2*i,1+n) for i in a)
qs=[qp(a) for a in ((1,2,0),(1,0,1),(0,1,2),(0,2,1),(-2,0,1),(1,1,1),(2,1,0))]
def adj(q):
 col=[qm(qm(q,unit(i)),qc(q))[1:] for i in (1,2,3)]
 return tuple(tuple(col[j][i] for j in range(3)) for i in range(3))
I=adj(one); zero=tuple(tuple(F(0) for _ in range(3)) for _ in range(3))
def sc(x,c):return tuple(tuple(c*i for i in row) for row in x)
def add(x,y):return tuple(tuple(i+j for i,j in zip(a,b)) for a,b in zip(x,y))
def sub(x,y):return add(x,sc(y,-1))
def mm(x,y):return tuple(tuple(sum(x[i][k]*y[k][j] for k in range(3)) for j in range(3)) for i in range(3))
def prodm(xs):
 o=I
 for x in xs:o=mm(o,x)
 return o
# Timelike temporal adjoint transport A(x) in arbitrary untwisted local gauge,
# physical antiperiodic spatial/temporal spin signs retained in words (the
# common temporal spin sign cancels in the change of frame of spatial links).
N=4; sites=list(product(range(N),repeat=3))
coord=lambda x,ax,dir:tuple((u+(dir if i==ax else 0))%N for i,u in enumerate(x))
A={x:r.choice(qs) for x in sites}
S={(t,x,j):r.choice(qs) for t in range(2) for x in sites for j in range(3)}
def get(t,x,j,d):
 y=coord(x,j,d)
 return ((S[t,x,j] if d==1 else qc(S[t,y,j])), -1 if (x[j]==(N-1 if d==1 else 0)) else 1, y)
paths=0; checks=0; defect_checks=0
for length in range(1,9):
 for replica in range(2):
  x=r.choice(sites); x0=x; word=[]; later=[]
  for h in range(length):
   if replica==1 and length>=4: j,d=((0,1),(1,1),(0,-1),(1,-1))[h%4]
   else:j,d=r.randrange(3),r.choice((1,-1))
   q0,sgn,y=get(0,x,j,d);q1,_,_=get(1,x,j,d)
   lift=qm(qm(A[x],q1),qc(A[y]))
   plaquette=qm(lift,qc(q0))
   orig=sc(adj(q0),sgn); nxt=sc(adj(lift),sgn)
   assert nxt==mm(adj(plaquette),orig)
   # Frobenius squared difference of SO(3) rotations=8(1-t²), twice op².
   delta=sub(nxt,orig);t=plaquette[0]
   assert sum(v*v for row in delta for v in row)==8*(1-t*t)<=16*(1-t)
   word.append((orig,nxt,delta));later.append(sc(adj(q1),sgn)); x=y;defect_checks+=1
  actual=prodm([w[1] for w in word]); paths+=1
  assert actual==mm(mm(adj(A[x0]),prodm(later)),adj(qc(A[x])))
  for m in range(0,min(length,4)+1):
   keep=zero;rem=zero
   for k in range(m+1):
    for holes in combinations(range(length),k):
     keep=add(keep,prodm([w[2] if i in holes else w[0] for i,w in enumerate(word)]))
   for holes in combinations(range(length),m+1):
    last=holes[-1]
    rem=add(rem,prodm([w[2] if i in holes else (w[0] if i<last else w[1]) for i,w in enumerate(word)]))
   assert actual==add(keep,rem);checks+=1
# Scattered stars, overlaps, and repeated oriented crossings. Verify incidence
# sum before expectation, never simulate independent plaquette energies.
faces={};edges=set()
for x in sites:
 for i,j in combinations(range(3),2):
  es=((x,i),(coord(x,i,1),j),(coord(x,j,1),i),(x,j))
  faces[x,i,j]=es;edges.update(es)
ener={p:F(r.randint(0,28),14) for p in faces};stars={e:sum(ener[p] for p,f in faces.items() if e in f) for e in edges}
star_checks=0
for k in (1,2,4,15,47):
 for _ in range(9):
  chosen=r.sample(sorted(edges),k);w={e:r.randrange(1,34) for e in chosen};tot=sum(w.values())
  w={e:F(v,tot) for e,v in w.items()};theta={p:sum(w.get(e,0) for e in f) for p,f in faces.items()}
  assert sum(theta.values())==4 and max(theta.values())<=1
  assert sum(w[e]*stars[e] for e in w)==sum(ener[p]*v for p,v in theta.items());star_checks+=1
s=F(49,50);c=F(97,200)
for i in range(55):
 D=F(i,100)
 for j in range(101):
  th=F(j,100);p=th*s;v=th*D
  assert p*p+(1+p)*v*v <= (p+c*v)**2
print(f'{paths} rational noncommuting AP Wilson paths; {defect_checks} exact adjoint plaquette identities; {checks} ordered Newton truncations; {star_checks} scattered star incidence bounds; {55*101} exact scaled tilt checks.')
# Genuine SU(2) Haar projector, not a discretized fit. A repeated heavy g
# interleaved with earlier matrices and an inverse need not be contiguous.
import sympy as sp
from math import prod as iprod
g=sp.symbols('g0:4', real=True)
# Ad(g) = quadratic on the unit sphere; integer polynomial before integration.
columns=[qm(qm(g,unit(i)),qc(g))[1:] for i in (1,2,3)]
G=sp.Matrix(3,3,lambda i,j:columns[j][i]); A0=sp.Matrix(adj(qs[0])); A1=sp.Matrix(adj(qs[1]))
def s3integral(pol):
 pol=sp.Poly(pol,*g);v=0
 for degrees,coeff in pol.terms():
  if any(d%2 for d in degrees):continue
  k=sum(degrees)//2
  v+=coeff*F(iprod(iprod(range(1,d,2)) for d in degrees),iprod(range(4,4+2*k,2)))
 return v
for d,M in [(1,A0*G*A1),(2,G*A0*G.T*A1)]:
 st=qs[3];t=sum(a*b for a,b in zip(st,g));ker=sum((2*j+1)*sp.chebyshevu(2*j,t) for j in range(d+1))
 for i,j in ((0,1),(1,2),(2,0)):
  f=M[i,j]
  assert s3integral(ker*f)==f.subs(dict(zip(g,st)))
# Combinatorial/PW dimension and sup majorant; use sqrt(2j+1)≤2j+1.
for d in range(1,101):assert sum((2*j+1)**3 for j in range(d+1))<=8*(d+1)**4
print("6 exact normalized SU(2) Haar/Peter-Weyl recovery tests with interleaved actual adjoint words; 100 polynomial-basis cost checks.")
