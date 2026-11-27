from itertools import product
from fractions import Fraction as F
from math import factorial,comb
from count import roster,N,shift
import json
def ln_small(x,n=31):
 z=(x-1)/(x+1)
 val=2*sum(z**(2*j+1)/(2*j+1) for j in range(n+1))
 return val,val+2*z**(2*n+3)/((2*n+3)*(1-z*z))
L2=ln_small(F(2))
def ln(x):
 assert x>=1
 k=0
 while x>=2:x/=2;k+=1
 z=(x*10**24).__floor__()
 l,_=ln_small(F(z,10**24));_,h=ln_small(F(z+1,10**24))
 return l+k*L2[0],h+k*L2[1]
def bessel(n,x,J=100):
 h=F(x,2)**n/factorial(n); s=h
 for j in range(1,J+1): h*=F(x*x,4*j*(j+n));s+=h
 h*=F(x*x,4*(J+1)*(J+1+n))
 return s,s+h/(1-F(x*x,4*(J+2)*(J+2+n)))
k=29
i,iu=bessel(1,k);a,au=bessel(2,k)
mu=a/iu; muh=au/i
z=F(2,k)*i
V=N**3
p8=8*sum(n*mu**j for j,n in roster.items())/(3*V)-F(2*V+1,3*V)*(k*muh-ln(z)[0])
def mg(n):return F(0) if n%2 else F(comb(n,n//2),4**(n//2)*(n//2+1))
from roster import calc,candidates
R0,R1,L=calc(candidates(0,1))
newp8=(8*sum(n*mu**j for j,n in R0.items())-(2*V+1-L)*(k*muh-ln(z)[0])+sum(n*ln((2/t)*bessel(1,t)[0])[0] for row,n in R1.items() if (t:=F((10**20*8*sum(c*mu**j for j,c in row)).__floor__(),10**20))))/(3*V)
assert newp8>F("4.42562055442")
def pressure(s):
 f=[3*s,F(24),-12*s]
 t=[F(1)]; z0=F(0); J=192
 for n in range(J+1):
  z0+=sum(a*mg(j) for j,a in enumerate(t))
  c=[F(0)]*(len(t)+2)
  for j,a in enumerate(t):
   for x,b in enumerate(f): c[j+x]+=a*b/(n+1)
  t=c
 b=F(24)+15*s
 r=b**(J+1)/factorial(J+1)/(1-b/(J+2))
 l,u=z0-r,z0+r
 return (ln(u)[1]+(3*s+12/s-ln(l)[0])/N**2)/3
clipped=[]
for tilt in (F(7,5),F(23,16),F(3,2),F(49,32),F(25,16),F(8,5),F(13,8),F(7,4)):
 up=pressure(tilt)
 clipped.append(((newp8-up)/tilt,tilt,up))
ch,t,aux=max(clipped)
upper=(12+F(3,1259712))*(3-ch)/4
assert ch>F(".545") and upper<F("7.365")
print(json.dumps(dict(active_exact_integrations=L,prior_p_bound=float(p8),improved_p_bound=float(newp8),delta_p=float(newp8-p8),certificate_tilt=str(t),adjoint_plaquette_lower=float(ch),B_upper=float(upper),unclosed_adjoint_gate=1.3517),indent=2))
# Exact product-trial variances. Interval dependency is conservative.
def bnds(j):
    rholo,rhohi=1-4*muh/k,1-4*mu/k
    return (F(3,4)*(1-rhohi**j),1-mu**(2*j))
al,ah=bessel(2,32);bl,bh=bessel(1,32)
min_slope=al/bh/64
Clo=Chu=F(0)
for row,n in R1.items():
    mlo=8*sum(c*mu**j for j,c in row)
    mhi=8*sum(c*muh**j for j,c in row)
    # Directed rational endpoints to keep factorial arithmetic inexpensive.
    mlo=F(int(mlo*10**12),10**12)
    mhi=F(int(mhi*10**12)+1,10**12)
    ahi=bessel(2,mhi)[1]/bessel(1,mhi)[0]
    max_slope=ahi/(2*mlo)
    vv=[sum(c*bnds(j)[z] for j,c in row)*64 for z in (0,1)]
    Clo+=n*min_slope*vv[0]/(3*V)
    Chu+=n*max_slope*vv[1]/(3*V)
ch_new=ch+Clo/t
upper_new=(12+F(3,1259712))*(3-ch_new)/4
assert 0<Clo<Chu<F('.2')
print(json.dumps(dict(lower_true_fluctuation_correction=float(Clo),upper_true_fluctuation_correction=float(Chu),variance_uses_true_staple_rosters=True,corrected_native_p0_lower=float(newp8+Clo),adjoint_plaquette_lower=float(ch_new),B_upper=float(upper_new),reaches_point_one=Clo>F('.1')),indent=2))
# For each true active edge, verify that its four staple paths have disjoint links.
seen=0
pick=candidates(0,1)
for x in product(range(N),repeat=3):
 if not pick(x,0):continue
 walls=[]
 for j in (1,2):
  def back(v):
   w=list(v);w[j]=(w[j]-1)%N;return tuple(w)
  walls.extend([{(x,j),(shift(x,j),0),(shift(x,0),j)},
                {(back(x),j),(back(x),0),(shift(back(x),0),j)}])
 assert len(set.union(*walls))==12
 seen+=1
assert seen==L
