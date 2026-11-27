from fractions import Fraction as Q
from itertools import zip_longest
from math import factorial as fact
from native48_rational_gram_api import plus,times,neg,div,box
import json,sys
lam=Q(sys.argv[1]); assert 0<=lam<=1
N=13; J=16; DE=32
def add(p,q):return [a+b for a,b in zip_longest(p,q,fillvalue=Q())]
def sc(p,k):return [a*k for a in p]
def mul(p,q):
 a=[Q()]*(len(p)+len(q)-1)
 for i,v in enumerate(p):
  for j,w in enumerate(q):a[i+j]+=v*w
 return a
def accum(a):return sum_polynomial(a)
def sum_polynomial(a):
 p=[Q()]
 for x in a:p=add(p,x)
 return p
U=[[Q(1)],[Q(0),Q(2)]]
for n in range(1,N):U.append(add([Q()]+sc(U[-1],2),sc(U[-2],-1)))
def moment(j):return Q() if j%2 else Q(fact(j),4**(j//2)*fact(j//2)*fact(j//2+1))
def paper(p):return sum(v*moment(j) for j,v in enumerate(p))
a=[];ak=[];eps=Q()
for n in range(N+1):
 def z(j):return Q(1,2**(n+2*j)*fact(j)*fact(n+j+1))
 a.append(sum(z(j) for j in range(J)))
 ak.append(sum((n+2*j)*z(j) for j in range(J)))
 eps=max(eps,2*(n+2*J)*z(J))
# |a_n|<=e, |a_n'|<=e from normalized projection. These deliberately loose
# constants bound both pointwise coefficient error and its k derivative.
L=2**(N+1)*fact(N+2); T=Q(4,3*L); d=N+2
Sn=sum((n+1)**2 for n in range(N+1))
t3=2*d*d*T**3; t3k=6*d**3*T**3
err3=81*Sn*eps+t3; err3k=243*Sn*eps+t3k
def series(sign=1,der=0):return [Q(sign**j*(j if der else 1),fact(j)) for j in range(DE+1)]
E=series(-1); Ek=series(-1,1)
Er=[v*lam**j for j,v in enumerate(E)]; Erk=[v*lam**j for j,v in enumerate(Ek)]
ee=Q(2*(DE+1),fact(DE+1))
def rail(orientation,a,ak):
 return (sum_polynomial(sc(U[n],(n+1)*a[n]**3*orientation**n) for n in range(N+1)),
         sum_polynomial(sc(U[n],3*(n+1)*a[n]**2*ak[n]*orientation**n) for n in range(N+1)))
A,Ak=rail(1,a,ak)
aR=[];akR=[]
for n in range(N+1):
 z=lambda j:lam**(n+2*j)*Q(1,2**(n+2*j)*fact(j)*fact(n+j+1))
 aR.append(sum(z(j) for j in range(J)))
 akR.append(sum((n+2*j)*z(j) for j in range(J)))
C,Ck=rail(-1,aR,akR)
Braw=mul(Er,C); Brawk=add(mul(Erk,C),mul(Er,Ck))
# exact true K3 and exp sup <=e^3, e; derivatives <=3e^3, e.
# polynomial approximants obey the same absolute bounds by positive coefficient
# majorants of the unfrustrated kernels at t=1.
er=3*err3+27*ee
erk=3*(err3+err3k)+108*ee
b=[paper(mul(Braw,U[n]))/Q(n+1) for n in range(N+1)]
bk=[paper(mul(Brawk,U[n]))/Q(n+1) for n in range(N+1)]
B=sum_polynomial(sc(U[n],(n+1)*aR[n]**2*b[n]) for n in range(N+1))
Bk=sum_polynomial(sc(U[n],(n+1)*(2*aR[n]*akR[n]*b[n]+aR[n]**2*bk[n])) for n in range(N+1))
# Frustrated B arm has six edges. |b_n|<=e^4<81, |b_n'|<=4e^4<324.
# finite approximants bounded likewise by underlying absolute coefficient bounds.
errB=Sn*(486*eps+9*er)+2*d*d*T*T*81
errBk=Sn*(2916*eps+18*er+9*erk)+2*d*d*T*T*(162*d+324)
# Kernels A,B,marked have 3,6,1 edges; replace approximants by true bounds + errors.
# common safe radius for all four raw integrals, including mixed derivatives.
err=max(err3,err3k,errB,errBk,ee)
radius=10**8*err
assert radius<Q(1,10**12)
D=mul(mul(A,B),E)
Dk=sum_polynomial((mul(mul(Ak,B),E),mul(mul(A,Bk),E),mul(mul(A,B),Ek)))
S=[Q(1,3),Q(1),Q(-1,3)]
Sk=[Q(2,3),Q(1),Q(-2,3)]
H=mul(D,S); Hk=add(mul(Dk,S),mul(D,Sk))
def enc(x):
 D=10**20
 return [str(Q(x[0]*D//1,D)),str(Q(-(-x[1]*D//1),D))]
def raw(boxes):
 M,Mk,Q0,Qk=boxes
 f=div(Q0,M)
 return dict(M=enc(M),Mk=enc(Mk),Q=enc(Q0),Qk=enc(Qk),hessian=enc(f),
  flow=enc(div(plus(Qk,neg(times(f,Mk))),M)))
def atan(v):
 s=sum((-1)**i*v**(2*i+1)/(2*i+1) for i in range(30))
 return s,s+v**61/61
PI=plus(times((16,16),atan(Q(1,5))),neg(times((4,4),atan(Q(1,239)))))
m=[(Q(1,2),Q(1,2)),div((Q(2,3),Q(2,3)),PI)]
for j in range(2,max(map(len,(D,Dk,H,Hk)))):m.append(times((Q(j-1,j+2),)*2,m[-2]))
def int_half(p,side):
 v=(Q(),Q())
 for j,x in enumerate(p):v=plus(v,times((x*side**j,)*2,m[j]))
 return plus(v,box(Q(),radius/2))
fb=[box(paper(p),radius) for p in (D,Dk,H,Hk)]
tot=raw(fb)
out={str(side):[int_half(p,side) for p in (D,Dk,H,Hk)] for side in (-1,1)}
def norm(v):
 p=div(v[0],fb[0]);pd=div(plus(v[1],neg(times(p,fb[1]))),fb[0])
 f=div(v[2],v[0]);fd=div(plus(v[3],neg(times(f,v[1]))),v[0])
 return dict(mass=enc(p),mass_derivative=enc(pd),bin_hessian=enc(f),bin_flow=enc(fd),raw=[enc(x) for x in v])
def dec(x):return tuple(map(Q,x))
nn={k:norm(v) for k,v in out.items()}
within=(Q(),Q()); between=within
for v in nn.values():
 within=plus(within,times(dec(v['mass']),dec(v['bin_flow'])))
 between=plus(between,times(dec(v['mass_derivative']),dec(v['bin_hessian'])))


direct=div(fb[3],fb[0])
normterm=neg(times(div(fb[2],fb[0]),div(fb[1],fb[0])))
print(json.dumps(dict(lam=str(lam),flow=tot['flow'],raw_direct=enc(direct),normalization=enc(normterm),
                      fixed_mass=enc(within),nodal_score=enc(between),bins=nn,raw=tot,radius=str(radius)),indent=2))
