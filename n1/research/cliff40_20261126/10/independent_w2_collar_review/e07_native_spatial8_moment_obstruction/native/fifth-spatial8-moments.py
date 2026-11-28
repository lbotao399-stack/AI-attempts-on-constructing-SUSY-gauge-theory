import json
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from functools import lru_cache
from math import factorial,comb,isqrt
from check import I,haar
from opposite import Ib
def read(p,sha,lines=False):
 p=Path(p);assert sha256(p.read_bytes()).hexdigest()==sha
 return [json.loads(z) for z in p.read_text().splitlines()] if lines else json.loads(p.read_text())
S=read('fifth-dominant-spatial8.jsonl','bec0ee49a8abca4a8ecb5ab6199c64ca992f0eaa6f6932488e776cf90a4a9062',True)
N=read('fifth-node-dominant-null.json','dda18e47b99a82de56a832ee3a7ff1cd815c70aea9f6d00cee8300a3bd565e6d')
x=F(S[1]['h0_exact']);assert all(F(row['h0_exact'])==x for row in S[1:])
r=1-x*x; T=1<<142
e=isqrt(r.numerator*T*T//r.denominator); y=I(F(e,T),F(e+1,T))
assert y.l*y.l<=r<=y.h*y.h
@lru_cache(None)
def tm(t,k):
 p=sum((F(t**j,factorial(j))*haar(k+j) for j in range(192)),F(0))
 err=F(t**192,factorial(192))/(1-F(t,193))
 return I(p-err,p+err)
@lru_cache(None)
def moment(t,k,a):
 if a%2:return I(0)
 j=a//2
 p=sum((I((-1)**v*comb(j,v))*tm(t,k+2*v) for v in range(j+1)),I(0))
 return p.div(I(2*j+1)*tm(t,0))
@lru_cache(None)
def hcoef(n,j):return F((-1)**j*2**(n-2*j)*comb(n-j,j))
@lru_cache(None)
def yp(j):return I(1) if j==0 else y*yp(j-1)
@lru_cache(None)
def one(t,n,ins,axis=0,noncentral=0):
 z=I(0)
 for v in range(n//2+1):
  m=n-2*v;a=hcoef(n,v)
  for d in range(m+1 if noncentral else 1):
   if (d+axis)%2:continue
   a2=a*comb(m,d)*(x**(m-d)*noncentral**d if noncentral else 1)
   for j,c in enumerate(ins):
    if c:z=z+I(a2*c)*yp(d)*moment(t,m-d+j,d+axis)
 return z
q0=(0,1,0,-1);q2=(0,0,0,1,0,-1);unity=(1,);norm2=(0,0,1);lin=(0,1)
@lru_cache(None)
def pref(t,n,f):return one(t,n,f)
L=32
j=L+2
tail=F(j*j*4**j,4*factorial(j))/(1-F(16,j+1))/(1-F(4*(j+1),j*j))
Ibox=I(-tail,tail)
def outer(q,s,w,leg,ax):
 vals=[]
 for n in range(L+1):
  legs=(q,s,w);ts=(24,40,40)
  a=I(F(1,4*(n+1)))*I(*Ib(n+1,8))
  for k in range(3):
   t=ts[k];v=legs[k]
   a=a*(one(t,n,v,ax,-1 if k==0 else 1) if k==leg else pref(t,n,v))
  vals.append(a)
 return sum(vals,I(0))+Ibox
Phi=[outer(q0,unity,unity,0,0),outer(q2,unity,unity,0,0),outer(q0,unity,unity,0,2),
     outer(q0,norm2,unity,1,0),outer(q0,unity,unity,1,2),
     outer(q0,unity,norm2,2,0),outer(q0,unity,unity,2,2),outer(q0,unity,lin,2,1)]
assert Phi[-1].l>0
def ch(n,x):
 a,b=0,1
 for i in range(n):a,b=b,2*x*b-a
 return b
central=sum((I(ch(n,x)/F(4*(n+1)**2))*I(*Ib(n+1,8))*one(24,n,q0)*one(40,n,unity)*one(40,n,unity) for n in range(L+1)),I(0))+Ibox
assert max(central.l,Phi[0].l)<=min(central.h,Phi[0].h)
assert max(Phi[3].l,Phi[5].l)<=min(Phi[3].h,Phi[5].h)
assert max(Phi[4].l,Phi[6].l)<=min(Phi[4].h,Phi[6].h)
def inverse(A):
 n=len(A);Q=[r+[F(j==i) for j in range(n)] for i,r in enumerate(A)]
 for i in range(n):
  j=max(range(i,n),key=lambda j:abs(Q[j][i]));assert Q[j][i]
  Q[i],Q[j]=Q[j],Q[i]
  z=Q[i][i];Q[i]=[v/z for v in Q[i]]
  for j in range(n):
   if i!=j:Q[j]=[a-Q[j][i]*b for a,b in zip(Q[j],Q[i])]
 W=[q[n:] for q in Q]
 assert all(sum(a*b for a,b in zip(r,c))==int(i==j) for i,r in enumerate(A)for j,c in enumerate(zip(*W)))
 return W
B=[list(map(F,v)) for v in S[0]['matrix']]
W=inverse(B); wt=[sum((q*I(f) for f,q in zip(col,Phi)),I(0)) for col in zip(*W)]
for j,c in enumerate(zip(*B)):
 Z=sum((v*I(s) for v,s in zip(wt,c)),I(0));assert max(Z.l,Phi[j].l)<=min(Z.h,Phi[j].h)
def dd(x):return [float(x.l),float(x.h)]
def ex(x):return list(map(str,[x.l,x.h]))
# Previously proven hidden direction: apply proposed weights to the eight exact values.
a=F(49,625);b=F(9,25)
Rmom=moment(32,1,0)+moment(32,3,0)*I(-1)
pv=[]
for row in S[1:]:
 q=F(row['q_s_numerators_den16'][0],16);w=F(row['w_exact'][0])
 pv.append(I((1-x*x)*q*(1-q*q)*(w*w-a)*(w*w-b))*Rmom)
test=sum((a*b for a,b in zip(wt,pv)),I(0))
true=I(*N['full_native_wilson_marked_polynomial_null_mode_integral_raw_exact'])
diff=test+true*I(-1)
assert diff.l>F(1,10) or diff.h<-F(1,10)
stored_width=sum(max(abs(t.l),abs(t.h))*(F(b['mark_reduced_exact'][1])-F(b['mark_reduced_exact'][0])) for t,b in zip(wt,S[1:]))
assert stored_width>F(2,10**10)
print(json.dumps(dict(status='EIGHT_ACTUAL_SHARED_WILSON_MOMENTS_AND_STRICT_RANK8_OMITTED_MODE_FAILURE',
 true_composite_fully_integrated_native_low_spin_basis=S[0]['basis'],
 native_moments_exact=list(map(ex,Phi)),native_moments_display=list(map(dd,Phi)),
 functional_weights_exact=list(map(ex,wt)),functional_weights_display=list(map(dd,wt)),
 moment_clause='exact same native q/s/w bare reference with shared physical exp(8 Re(w s h^-1 q^-1)); h fixed at dominant and r already integrated in coefficient',
 physical_native_mark_not_assumed_in_rank8=True,
 exact_central_reconvolution_and_s_w_symmetric_moments_passed=True,
 propagated_8_row_raw_input_width_display=float(stored_width),
 omitted_null_mode_rank8_prediction_display=dd(test),omitted_null_mode_actual_whole_moment_display=dd(true),omitted_null_mode_discrepancy_display=dd(diff),
 pointwise_Bessel_uniform_raw_tail_upper_display=float(tail),total_abs_functional_weight_upper_display=float(sum(max(abs(z.l),abs(z.h)) for z in wt)))))
