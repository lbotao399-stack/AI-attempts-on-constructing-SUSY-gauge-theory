"""Independent finite exact checks for the R138 shell response, no physics certification."""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product
from pathlib import Path
from hashlib import sha1
HOME = Path(__file__).resolve().parents[1]
# Both published layout and original working layout are accepted for source replay.
def pin(name, wanted, folders):
    roots=[Path(__file__).resolve().parent] + [HOME/f for f in folders]
    found=[]
    for root in roots:
        if root.exists():
            for p in (p for alias in (name if isinstance(name,tuple) else (name,)) for p in root.rglob(alias)):
                d=p.read_bytes()
                if sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()==wanted:found.append(p)
    assert found,name
pin('double_shell137.md','4af341540d180e6e45af8b0722290289cd2d4de2',['r137_research','r137_leads/replay_repo'])
pin('capped_source_trace135.md','754a39db6bee776b6476764634c341c3329efa33',['r135_research','r137_leads/replay_repo'])
pin('collective134.md','97ad7d945335f44be0571344c4142ff9559f9e96',['r134_research','r137_leads/replay_repo'])
pin(('actual_variance_endpoint.md','variance_endpoint_candidate.md'),'fe2de8ad9142b770af4af3c92f6054351554e8e0',['r96_research'])
# Reproduce the hard direction in the actual Brownian garbling and B*B sign
# using a finite positive Markov chain, all functions centered in the true law.
def dot(a,b,w):return sum((x*y*z for x,y,z in zip(a,b,w)),Q())
markov=0
for c in range(1,8):
  for d in range(1,6):
    pi=[Q(c,c+d), Q(d,c+d)]
    KT=[[Q(1,4),Q(1,4),Q(1,2)],[Q(1,6),Q(1,2),Q(1,3)]]
    bridge=[[Q(1,3),Q(2,3)],[Q(3,5),Q(2,5)],[Q(4,7),Q(3,7)]]
    py=[sum(pi[x]*KT[x][y] for x in range(2)) for y in range(3)]
    pz=[sum(py[y]*bridge[y][z] for y in range(3)) for z in range(2)]
    f=[pi[1],-pi[0]]
    hy=[sum(pi[x]*KT[x][y]*f[x] for x in range(2))/py[y] for y in range(3)]
    hz=[sum(py[y]*bridge[y][z]*hy[y] for y in range(3))/pz[z] for z in range(2)]
    g=[hy[y]-sum(bridge[y][z]*hz[z] for z in range(2)) for y in range(3)]
    m=[sum(KT[x][y]*g[y] for y in range(3)) for x in range(2)]
    condvar=sum(pi[x]*sum(KT[x][y]*(g[y]-m[x])**2 for y in range(3)) for x in range(2))
    assert condvar==dot(g,g,py)-dot(m,m,pi)
    assert 0<=dot(m,m,pi)<=dot(g,g,py)<=dot(f,m,pi)
    assert dot(f,m,pi)==dot(hy,hy,py)-dot(hz,hz,pz)
    markov+=1
# Independent Gaussian polynomial score/Bessel: Y = shift + G, two quaternion
# links. Integrate each polynomial exactly using Gaussian moments; explicitly
# remove radial components of the ambient gradient. No Monte Carlo.
def normal(n):
    if n%2:return Q(0)
    return Q(factorial(n),2**(n//2)*factorial(n//2))
def moment(n,a):return sum(comb(n,i)*a**(n-i)*normal(i) for i in range(n+1))
def prod(v):
    z=Q(1)
    for y in v:z*=y
    return z
def scoremoment(n,a):return sum(comb(n,i)*a**(n-i)*normal(i+1) for i in range(n+1))
def tup(n):
    return tuple(n.get(i,0) for i in range(8))
mset=[tup({}),tup({0:1,1:1}),tup({0:2,6:1}),tup({3:1,4:1}),tup({7:3}),tup({2:1}),tup({3:3,2:1})]
q1=(Q(3,5),Q(4,5),Q(0),Q(0)); q2=(Q(0),Q(0),Q(5,13),Q(12,13))
gauss=0
for iT in range(1,5):
 for k in range(1,6):
  U=q1+q2; a=[iT*t for t in U]; coeff=[Q((-1)**(k*i)*(k+i+1),i+2) for i in range(len(mset))]
  def mval(v):return prod([moment(n,z) for n,z in zip(v,a)])
  h=sum(c*mval(t) for c,t in zip(coeff,mset))
  h2=sum(c*d*mval([x+y for x,y in zip(t,j)]) for c,t in zip(coeff,mset) for d,j in zip(coeff,mset))
  v=[]
  for j in range(8):
    z=sum(c*prod([scoremoment(n,a[i]) if i==j else moment(n,a[i]) for i,n in enumerate(t)]) for c,t in zip(coeff,mset))
    der=sum(c*prod([n*moment(n-1,a[i]) if i==j and n else (0 if i==j else moment(n,a[i])) for i,n in enumerate(t)]) for c,t in zip(coeff,mset))
    assert z==der;v.append(z)
  assert sum(x*x for x in v)<=h2-h*h
  tangent=v.copy()
  for b in (0,4):
    rad=sum(v[b+j]*U[b+j] for j in range(4))
    for j in range(4):tangent[b+j]-=rad*U[b+j]
  assert sum((iT*x)**2 for x in tangent)<=iT*iT*(h2-h*h)
  gauss+=1
# Exact homogeneous coherent kernel at total degree n and tangent
# gradient cross-kernel. No exponential is numerically approximated.
from itertools import combinations_with_replacement
def exponent_words(n):
  for seq in combinations_with_replacement(range(4),n):yield tuple(seq.count(i) for i in range(4))
def multi_coef(m):return factorial(sum(m))//prod([factorial(n) for n in m])
def mon(u,m):return prod([u[i]**m[i] for i in range(4)])
def dmon(u,v,m):
  z=Q(0)
  for i,a in enumerate(m):
    if a:
      p=list(m);p[i]-=1;z+=a*v[i]*mon(u,p)
  return z
coh=0
for u,v in [(q1,(Q(-4,5),Q(3,5),Q(0),Q(0))),(q2,(Q(1),Q(0),Q(0),Q(0)))]:
 for n in range(9):
  words=list(exponent_words(n))
  assert sum(multi_coef(m)*mon(u,m)**2 for m in words)==1
  assert sum(multi_coef(m)*mon(u,m)*dmon(u,v,m) for m in words)==0
  assert sum(multi_coef(m)*dmon(u,v,m)**2 for m in words)==n
  for w in (q1,q2):
    assert sum(multi_coef(m)*mon(u,m)*mon(w,m) for m in words)==sum(x*y for x,y in zip(u,w))**n
  coh+=1
# Verify mixed finite marginals are not automatically tensor products,
# even for positive common-law shell states.
rho=[Q(1,9),Q(4,9),Q(1,9),Q(3,9)]
a=[-2,1]; b=[3,-1]
mx=[rho[0]+rho[1],rho[2]+rho[3]]; my=[rho[0]+rho[2],rho[1]+rho[3]]
C=sum(rho[2*i+j]*a[i]*b[j] for i,j in product(range(2),repeat=2))-sum(mx[i]*a[i] for i in range(2))*sum(my[j]*b[j] for j in range(2))
assert C and C==sum((rho[2*i+j]-mx[i]*my[j])*a[i]*b[j] for i,j in product(range(2),repeat=2))
print(f"4 source pins; {markov} exact garbling and conditional variance tests; {gauss} eight-real-coordinate Gaussian Stein/Bessel tangent fixtures; {coh} homogeneous symmetric powers with directional derivative and gauge-coordinate checks; common-law tensor countercontrol passed")

# The unobserved Hodge diffusion is checked only at finite matrix algebra
# level. Test a signed block-tridiagonal Hessian, non-scalar diagonal
# connection, opposite conjugations, positive supersymmetric transfer, and
# Fourier contraction under a commuting spatially uniform filter.
def mm(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):return [list(a) for a in zip(*A)]
def sc(A,s):return [[v*s for v in row] for row in A]
def plus(A,B):return [[x+y for x,y in zip(row,col)] for row,col in zip(A,B)]
def minus(A,B):return plus(A,sc(B,-1))
def Iden(d):return [[Q(i==j) for j in range(d)] for i in range(d)]
def quad(A,v):return sum(v[i]*a*v[j] for i,r in enumerate(A) for j,a in enumerate(r))
hodge=0
for L in (2,3,4,5):
 lev=[i//2 for i in range(2*L)]; n=len(lev)
 # Nearest-layer coupling is sign-indefinite: row-degree estimates are not
 # needed in the proof. Internal block terms do not acquire a cosh cost.
 K=[[Q((-1)**(i+j)*(1+i+j),23) if abs(lev[i]-lev[j])<=1 else Q() for j in range(n)] for i in range(n)]
 H=plus(sc(Iden(n),Q(30)),K)
 B=[[K[i][j] if lev[i]==lev[j]+1 else Q() for j in range(n)] for i in range(n)]
 for z in (Q(11,10),Q(7,5),Q(2)):
  A=[[z**(lev[i]-lev[j])*H[i][j] for j in range(n)] for i in range(n)]
  cosh=(z+1/z)/2
  assert minus(sc(plus(A,tr(A)),Q(1,2)),H)==sc(plus(B,tr(B)),cosh-1)
  for k in range(1,8):
    v=[Q((-1)**(i*k)*(1+(k+i)%4),4) for i in range(n)]
    assert quad(H,v)>=0
    assert quad(A,v)==quad(H,v)+(cosh-1)*quad(plus(B,tr(B)),v)
    hodge+=1
 # H0=d*d and H1=dd*, normalized by arbitrary rational edge rates.
 d=[[Q((x==e)-(x==e+1))*(1+Q(e,L)) for x in range(L+1)] for e in range(L)]
 H0=mm(tr(d),d); H1=mm(d,tr(d)); Q0=Iden(L+1); Q1=Iden(L)
 for m in range(8):
    assert mm(d,Q0)==mm(Q1,d)
    assert mm(tr(d),mm(Q1,d))==mm(H0,Q0)
    Q0=mm(Q0,H0);Q1=mm(Q1,H1)
    hodge+=1
# A translation-commuting reversible contraction on centered *random*
# site marks: covariance Fourier dominance via real cos/sin or direct PSD.
# Z4 orbits allow all characters to be real/imag unit phases; two distinct
# independent hidden components carry different slow-filter multipliers.
for trial in range(1,11):
 x=[Q((-1)**i*(trial+i),i+1) for i in range(4)]; y=[Q(trial*i+1,trial+1) for i in range(4)]
 x=[v-sum(x)/4 for v in x];y=[v-sum(y)/4 for v in y]
 for arp in (Q(0),Q(1,3),Q(3,5)):
    for k in range(4):
       re=[1,0,-1,0];im=[0,1,0,-1]
       def spec(f):return sum(f[j]*re[k*j%4] for j in range(4))**2+sum(f[j]*im[k*j%4] for j in range(4))**2
       assert arp**2*spec(x)+(1-arp)**2*spec(y)<=spec(x)+spec(y)
       hodge+=1
print(f"{hodge} exact Hodge weight Hermitian-part, gradient intertwiner, and common spatial Fourier contraction checks")
