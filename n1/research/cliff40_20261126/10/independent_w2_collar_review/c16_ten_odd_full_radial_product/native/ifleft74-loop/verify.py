from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
import csv,json
S=Path('native48_orbit_shell_sixth_interface89_exact.py').read_text()
exec(S[S.index('def add'):S.index('def raw')])
R=Path('ifleft74-loop')
def rd(n):
 ans={};count=[0,0,0]
 for kind,l,i,j,*x in csv.reader(open(R/f'raw{n}.csv')):
  l,i,j=map(int,(l,i,j));xx=list(map(Q,x));assert len(xx)==4
  assert xx[0]>0 and xx[2]>0
  if kind=='witness':ans[l,i,j]=tuple(xx[:2]),tuple(xx[2:])
  else:
   assert kind=='bank' and (i,j)==divmod(count[l],n)
   count[l]+=1
 assert count==[n*n]*3 and len(ans)==12
 return ans
A,B=rd(125),rd(131);assert set(A)==set(B)
for k in A:assert all(max(x[0],y[0])<=min(x[1],y[1]) for x,y in zip(A[k],B[k]))
def cv(z):return [float(p) for p in z]
def mult(u,z):return mul((Q(u),Q(u)),z)
r={};phys_delta=Q('2e-15')
# Conservative finite positive exponential/Bessel tail includes all kernel
# factors even after physical raw k; K0 scaled hulls suffice for witnesses.
M1,M2=Q('.043356'),Q('.0009452')
def f(l):return Q(1,prod(range(1,2*l+2,2))**2)
def series(m,start):
 # ratio r_{l+1}/r_l <=(2l+3)/(2l+1)/(2l+3)^8 <1/2,
 # and same after multiplication by 128+8*l.
 return 2*(2*start+1)*f(start)**4*m(start)
for i in (-1,1):
 for j in (-1,1):
  D=A[0,i,j];G=A[1,i,j];assert G[0][0]>Q('4e-8')*D[0][1]
  V=div(D[1],D[0])
  arc=div(G[0],D[0]);arck=sub(div(G[1],D[0]),mul(arc,V))
  vs=pad(mult(3,arc),phys_delta+series(lambda j:1,3))
  ks=pad(mult(3,arck),phys_delta+series(lambda j:256+8*j,3))
  r[str((i,j))]=dict(odd_opposite_orientation_over_K0=cv(vs),odd_contrast_k=cv(ks))
c=(1,1);m=(-1,-1);p=(1,-1);q=(-1,1)
minor=div(mul(A[0,*c][0],A[0,*m][0]),mul(A[0,*p][0],A[0,*q][0]))
minor=pad(sub(minor,(Q(1),)*2),Q('1e-14'))
def closure(e0,ek,E):
 # Kernel tail already measured relative to true full positive chain.
 raw=[e0,E*e0+ek,5*e0,(5*E+5)*e0+5*ek,30*e0,(30*E+55)*e0+30*ek]
 caps=[1,E,5,5*E+5,30,30*E+55]
 low=[(z+c*e0)/(1-e0) for z,c in zip(raw,caps)]
 dz,db,da,dd,dc,dt=low
 def prod_err(x,y,nx,ny):return abs(x)*ny+abs(y)*nx+nx*ny
 t1=prod_err(E,30,db,dc);t2=2*prod_err(5,5*E+5,da,dd)
 t3=2*prod_err(25,E,10*da+da**2,db)
 return dt+t1+t2+t3
norm=1-(3*M1**4+5*M2**4+series(lambda j:1,3))
b0=(5*M2**4+series(lambda j:1,3))/norm
bk=(5*M2**4*(128+16)+series(lambda j:128+8*j,3))/norm
E=json.load(open(R/'geometry.json'))['thermal_uniform_raw_bound']; assert E==397
cert_err=closure(b0,bk,E)
assert cert_err<Q('1.18e-6')
# Self-contained weaker evidence ignoring stronger inherited finite h6 a2.
generic0=series(lambda j:1,2)/(1-series(lambda j:1,1))
generick=series(lambda j:128+8*j,2)/(1-series(lambda j:1,1))
assert closure(generic0,generick,E)<Q('.00115')
slots=[[(o,i) for o in range(2) for i in range(4) if abs(o-i)<=d and (o+i+d)%2==0] for d in range(3)]
assert list(map(len,slots))==[2,3,4]
out=dict(geometry='native restricted 8 odds, close via true 4-h6 chain',witnesses=r,radial_four_corner_odds_ratio_minus_one=cv(minor),a2_certified_raw_relative_value_k_omission=list(map(float,(b0,bk))),a2_certified_raw_current_loop_log_kss_error=float(cert_err),generic_current_loop_log_kss_error=float(closure(generic0,generick,E)),supported_marked_transfer_slots=slots,n125_x_n131_witnesses_overlap_all=True,sha={str(R/p):sha256((R/p).read_bytes()).hexdigest() for p in ['geometry.json','radial.cpp','raw125.csv','raw131.csv']})
(R/'verified.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
