"""Actual source pins; cyclic transfers with contacts; hard pivot / Ward / sharpness guards."""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from itertools import product
from math import prod
root=Path(__file__).resolve().parents[1]
pins={
 'r111_research/native_stress_candidate111.md':'4bdf72ddcc85b10cab6873270fa63bec573754a5',
 'r111_research/spectral_stress_candidate.md':'9860c490d9bef8ee1f227e0c0df65e2b463c5a9b',
 'r116_research/ward_far116.md':'9dcfa3f04d992cad12cac8b5b1fedf37f29e49bc',
 'r126_research/shear126.md':'431557479446b457c7d37c4fa360c64019624763',
 'r126_research/shear_review126.md':'995fcec15b72ddee5208e0c10e2cb993be03fa02',
 'r126_research/clock_review126.md':'f526a89450acc68b9835e4c926135eed6ffd2a45',
 'r126_research/strand126.md':'fe5dcc548e258e2e7fdee27c526aa12cb5ed6765'}
for f,h in pins.items():
 p=Path(__file__).resolve().parent/Path(f).name
 if not p.exists():p=root/f
 b=p.read_bytes(); assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
# Finite cyclotomic specialization of actual symmetric N-ring lag sum.
# Arbitrary signed short coefficients are retained and removed only by interpolation.
P=193; N=64; w=pow(5,3,P); d=3; nodes=[13,15,17,19,21,23,25,27]; pivot=9
def inv(x):return pow(x%P,-1,P)
def zz(n):return (2-pow(w,n,P)-pow(w,-n,P))%P
Z=[zz(n) for n in nodes];assert len(set(Z+[zz(pivot)]))==9 and pow(w,N//2,P)==P-1
def poly_at(vals,x):
 return sum(v*prod((x-y)*inv(z-y)%P for y in Z if y!=z) for z,v in zip(Z,vals))%P
def hats(q,n,seed):
 def c(j):
  r=min(j,N-j)
  if r<d:return (seed+2*r)*(seed-r-1)
  return (pow(q,j-d,P)+pow(q,N-d-j,P))%P
 return sum(c(j)*pow(w,j*n,P) for j in range(N))%P
def phi(s,x):
 return prod((z-x)*inv(s+z)%P for z in Z)*inv(s+x)%P
rings=0; endpoint=0
for q in [0,1,2,3,4,6,8,9,12,15,21,34,42,53,71]:
 for n in [1,2,3,4,5,6,pivot]:
  x=zz(n);p=x*(1-x*inv(4))%P
  for seed in [-5,0,2]:
   v=(hats(q,n,seed)-poly_at([hats(q,j,seed) for j in nodes],x))%P
   if q in [0,1]:
    assert v==0;endpoint+=1;continue
   s=(1-q)**2*inv(q)%P
   if min((s+z)%P for z in Z+[x])==0:continue
   coeff=(pow(q,-d-1,P)*(1-pow(q,N,P))*(1-q*q))%P
   assert v==coeff*phi(s,x)%P
   if s*(4+s)%P:
    D=coeff*inv(s)%P;sig2=(inv(q)-q)**2*inv(4)%P
    assert sig2==s*(1+s*inv(4))%P
    assert p*v%P==D*sig2*p*phi(s,x)*inv(1+s*inv(4))%P
   rings+=1
# Actual real signs, ratio, retained BOTH source shift factors at the common-cell center.
ratio=0
for q in [F(1,100),F(1,3),F(1,2),F(7,8),F(99,100),F(1023,1024)]:
 s=(1-q)**2/q;zv=[F(j,8) for j in range(12,26,2)];t=F(3,4)
 ph=lambda y:prod((z-y)/(z+s) for z in zv)/(y+s)
 C=prod(z/(z-t) for z in zv)
 for x in [F(1,2**j) for j in range(1,14)]+[t]:
  assert 0 < x*ph(x)<=t*C*ph(t)
  k=x*(1-x/4)*ph(x)/(1+s/4)
  sig=(1/q-q)/2
  assert 0<k<=x/(s+x) and k*sig**2==x*(1-x/4)*ph(x)*s
  for u in [F(-3,7),F(1,5),F(0),F(9,4)]:
   for rawA in [F(-4,3),F(1,10),F(6),F(0)]:
    V=sig*rawA+u
    assert abs(abs(V)-abs(sig*rawA))<=abs(u)
    for short in [-11,0,3]:
     g=k*(sig*rawA)**2; B=F(short+1,11)
     assert abs(abs(B-(short+g))-g)<=abs(B)+abs(short)
     assert max(0,B-(short+g))<=abs(B)+abs(short)
     ratio+=1
# Explicit actual finite periodic center differences and original H weights on the two cuts.
# Arbitrary bare site U,T fields as a check of the geometric identity, not a Wilson measure.
def shift(x,i,n):
 X=list(x);X[i]=(X[i]+n)%3;return tuple(X)
I=list(range(4));pts=list(product(range(3),repeat=4))
def av(f,i):return {x:(f[x]+f[shift(x,i,1)])/2 for x in pts}
def cen(f,i):return {x:(f[shift(x,i,1)]-f[shift(x,i,-1)])/2 for x in pts}
def back(f,i):return {x:f[x]-f[shift(x,i,-1)] for x in pts}
def filt(f,idx):
 for i in idx:f=av(f,i)
 return f
geom=0
for tau in I:
 T=[{x:F((1+i)*(2+x[tau])**2 + (3+x[i])*(x[(i+1)%4]-x[(tau+2)%4])) for x in pts} for i in I]
 V={x:sum(back(T[i],i)[x] for i in I) for x in pts}
 actual=filt(V,I)
 D=[cen(filt(T[i],[j for j in I if j!=i]),i) for i in I]
 assert all(actual[x]==sum(u[x] for u in D) for x in pts);geom+=len(pts)
# Exact Gaussian covariance and bounded-mark first/higher-chaos guards on two periodic grids.
# z(n)=2-2 cos(2 pi n/N) is rational for N=4,6; native p incl zero and hard.
gauss=0
for N,z,M in [(4,[0,2,4,2],2),(6,[0,1,3,4,3,1],2)]:
 Q=list(product(range(N),repeat=4)); m2=F(M*M,N*N)
 C={p:1/(m2+sum(z[j] for j in p)) for p in Q}
 G0=sum(C.values())/len(Q)
 assert G0<2
 # First chaos propagator dominant near the physical strict band; hard represented separately.
 # For its genuine time Green two-arc kernel, test the inverse cyclic tridiagonal operator
 # over the exact extension Q(sqrt(D)) by solving the periodic linear system directly.
 for p3 in list(product(range(N),repeat=3))[::13]:
  a=m2+sum(z[j] for j in p3)
  L=[[F((a+2) if i==j else -1 if (i-j)%N in [1,N-1] else 0) for j in range(N)]+[F(i==0)] for i in range(N)]
  for j in range(N):
   v=L[j][j]; L[j]=[u/v for u in L[j]]
   for i in range(N):
    if i!=j:
     f=L[i][j];L[i]=[u-f*v for u,v in zip(L[i],L[j])]
  sol=[u[-1] for u in L]
  for n in range(N):
   cos=[F(1)-F(z[k],2) for k in range(N)]
   assert sum(sol[i]*cos[n*i%N] for i in range(N))==C[(n,*p3)]
   filt2=prod(1-F(z[k],4) for k in (n,*p3))
   assert filt2*C[(n,*p3)]>=0
   gauss+=1
 # All 3-factor time sums: some constituent has native circular distance >=|u|/3.
 for a,b,c in product(range(N),repeat=3):
  k=(a+b+c)%N;assert 3*max(min(j,N-j) for j in (a,b,c))>=min(k,N-k)
print('PASS:',len(pins),'immutable source pins;',rings,'cyclic hard-pivot/filter residues,',endpoint,'static/q=0 contacts;',ratio,'exact positive interpolation, Ward norm and sign guards;',geom,'4-D divergence/cell identities;',gauss,'Gaussian native torus inverse/Fourier checks.')
