# Positive large-age scalar limit, controlled ideal L=3,J=6,κ=1,CA=2

This certifies the sign of the stationary large-age limit scalar, not the complete finite-age endpoint, actual native masks/coefficients, physical MOM, or a nonperturbative Q correction. The limiting integrand and matrix reduction are in np-axial-stationary-fixedpoint-numerical-dec27.md. Independent re-audit requested.

## 1. Exact split

Write s=|p|², t=w(p)^2, f=t'/t, v0=2tp/s, y0=2t(e−2p_e p/s)/s, r0=1+|v0|². For all nonprimary aliases, va=v−v0 and ya=y−y0. Let f_r=(w(u)^2)'/w(u)^2, δz=Σ(f_r−f)v_r and δy=Σ(f_r−f)y_r. Only aliases shifted in e direction enter δz,δy. (At sinc zero all products are extended by their polynomial quotient.) Then z=fv+δz and y_f=2b'e−4A'e=f y+δy. The full integrand divided by CA/κ is exactly

pp(r0/r)^2 + [4 y0·ya+2|ya|²+4f(y0·va+ya·v0+ya·va)]/r² + 2y·δz/r − 4(v·δz)(y·v)/r² + 2δy·v/r,

where pp=(8t²−16tt'p_e)/(s+4t²)^2. To verify, start from 2|y|²/r²+2y·z/r−4(v·z)y·v/r²+2y_f·v/r, insert f decomposition, and use y0·v0=−4t²p_e/s². Exact pp≥0. For u_e=p_e+2π n, f_r−f=8(1/p_e−1/u_e); multiplied by t_r the expression has a regular limit. One-dimensional factor (f_r−f)t_r=8[sinc(p_e/2)(2sin(p_e/2))^7/u_e^8−(2sin(p_e/2))^8/u_e^9]. This avoids division by p_e in all boxes.

Reflection p_i↦−p_i reindexes aliases; v transforms as a vector, y,z pick up the sign of e, y_f transforms as a vector. Every contracted scalar above is invariant. Thus normalized full cube integral is average over [0,π]^4.

## 2. Analytically positive origin cube

For p_i≤π/8<0.4, ρ=|p|≤0.8, t≥(149/150)^32>.8, |f|≤.7ρ. For aliases n≠0 in one dimension, |u|≥5.8|n| and |2sin(p_i/2)|≤p_i≤ρ. Using ζ(8)≤1+1/7, omitted (all nonprimary) mass ≤(1+2(1+1/7)(ρ/5.8)^8)^4−1≤1e−5ρ^8. δweighted mass only e-shift aliases is ≤16(1+1/7)ρ^7(1+.8/5.8)/5.8^8 times other three axis total mass ≤3e−5ρ^7. Consequently |va|≤4e−6ρ^8, |ya|≤6e−7ρ^8, |δz|≤1.1e−5ρ^7, |δy|≤2e−6ρ^7, since each nonprimary |u|≥5.8 and reflection e−2u(u·e)/|u|² has length one. Primary |v0|=2t/ρ≥1.6/ρ, |y0|≤2/ρ². Thus r≥2.5/ρ² and |r−r0|≤1.7e−5ρ^7. Ratio r0/r≥1−1e−5. Also pp≥8*.8²/(.8²+4)^2>.237. With |y|≤3/ρ², |v|≤3/ρ and the alias bounds, the four correction terms above in total absolute value <.001. This gives strictly positive integrand throughout origin cube, extending to CA/(2κ) at zero. We do not need quantitative origin integral lower bound.

## 3. Outer cube interval certificate

Partition [0,π]^4 into 8^4 equal rational fractions of π; omit the sole origin box. Code below evaluates exact split on the remaining 4095 closed boxes, retaining |n|∞≤1 and enclosing all other aliases. One-dimensional included t uses sinc Taylor enclosure; derivatives use the displayed removable formula. For n≥2 or n≤−2, |u_n|≥2π(|n|−1/2); the explicit bound
 Σ_{|n|≥2} |u_n|^(−k) ≤ 2(2π)^(−k)[(3/2)^(−k)+(3/2)^(1−k)/(k−1)]
from integral comparison bounds tails. For n=±1 use π denominator bound. Axis t tail is (2sin_max)^8 times this k=8 bound. Shift derivative weighted tail is 8[p_max^7 tail8+(2sin_max)^8 tail9]. Multiply by other axis total mass bounds and union-sum over the omitted axes. Any omitted four-dimensional alias has |u|≥3π. Thus v_a and y_a component errors bounded by 2*mass/(3π) and 2*mass/(3π)^2; δz,δy by same formulas for derivative mass. All such computations positive arithmetic; 1e−12 relative upward reserve is over 100× the ordinary IEEE roundoff accumulation (<100 products/sums/small integer powers per bound), with nextafter on final widening. Reverse triangle denominator lower uses outward arithmetic and outward sqrt. π enclosure [3.141592653589792,3.141592653589794] verified by e.g. Machin identity + rational arctangent alternating series. Sinc and derivative use alternating series of x=p/2, first 15 terms, remainder <1e−20 at x≤1.571; arithmetic outward. Monotonic sinc, dsinc on [0,π] follow integral representation (dsinc derivative integrates −s²cos(ps/2)/4); same holds up to 1e−14 beyond π. Sin bound uses sinc endpoint times x and includes 2e−15 upper reserve for the tiny extension beyond π. All lengths normalized by 8^4; math.fsum + nextafter, then use much larger absolute slack 1e−10. IEEE binary64 ordinary operations and correctly rounded sqrt assumed. Bound is not dependent on libm sin/cos.

Replay output: Taylor split 8 0.004678315302378211 0.19142972388415372 -0.020087874368830982. Therefore normalized outer integral >0.00467, origin integral nonnegative, full A_const>0.00467 canonical coefficient, or conservative >0.0046. This is an interval lower bound, not the numerical midpoint estimate .03098544. Full age series sign does not follow unless finite ages also controlled. This is an ideal formal asymptotic diagnostic only.

## 4. Reproducible code

```python

import numpy as np, itertools, math
pi=np.pi
# outward arithmetic: binary64 basic operations, nextafter. Endpoint trig evaluation padded by 64 ulps; formal cert replace by rational interval Taylor.
class I:
 def __init__(self,l,h=None): self.l=np.asarray(l);self.h=np.asarray(l if h is None else h)
 def __add__(a,b):
  b=iv(b);return I(np.nextafter(a.l+b.l,-np.inf),np.nextafter(a.h+b.h,np.inf))
 __radd__=__add__
 def __neg__(a):return I(-a.h,-a.l)
 def __sub__(a,b):return a+-iv(b)
 def __rsub__(a,b):return iv(b)+-a
 def __mul__(a,b):
  b=iv(b);p=np.array([a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h]);return I(np.nextafter(p.min(0),-np.inf),np.nextafter(p.max(0),np.inf))
 __rmul__=__mul__
 def __truediv__(a,b):
  b=iv(b);assert np.all((b.l>0)|(b.h<0)), (b.l.min(),b.h.max());return a*I(np.nextafter(1/b.h,-np.inf),np.nextafter(1/b.l,np.inf))
 def __rtruediv__(a,b):return iv(b)/a
 def sq(a):
  lo=np.where((a.l<=0)&(a.h>=0),0,np.minimum(a.l*a.l,a.h*a.h));hi=np.maximum(a.l*a.l,a.h*a.h);return I(np.maximum(0,np.nextafter(lo,-np.inf)),np.nextafter(hi,np.inf))
 def __pow__(a,n):
  if n==0:return iv(1)
  if n%2==0:return a.sq()**(n//2) if n>2 else a.sq()
  return a*(a**(n-1))
def iv(x):return x if isinstance(x,I) else I(x)
def pad(l,h):return I(l-2e-13,h+2e-13)
def sinc(p):return np.sinc(p/(2*pi))
def dsinc(p):
 x=p/2
 return np.where(abs(x)<1e-3,(-x/3+x**3/30-x**5/840)/2,(x*np.cos(x)-np.sin(x))/(2*x*x))
def sumI(a):return sum(a,iv(0))
def dot(a,b):return sumI([x*y for x,y in zip(a,b)])


# Rigorous Taylor endpoint enclosures with outward binary arithmetic.
# Convergent alternating series on 0<=p<=pi+1e-14. Bound omitted term by 1e-20.
def sc_endpoint(p,der=False):
 x=I(p)*.5
 if der: term=-x/6; acc=term
 else: term=I(np.ones_like(p)); acc=term
 # sum n=0..14 (sinc) or n=1..15 (d/dp sinc)
 for n in range(1,15):
  if der:term=term*(-x.sq())*(n+1)/n/((2*n+2)*(2*n+3))
  else:term=term*(-x.sq())/((2*n)*(2*n+1))
  acc=acc+term
 return I(np.nextafter(acc.l-1e-20,-np.inf),np.nextafter(acc.h+1e-20,np.inf))
def sc_box(x,der=False):
 low=sc_endpoint(x.h,der);high=sc_endpoint(x.l,der)
 return I(low.l,high.h)
def sin_box(x):
 lo=sc_endpoint(x.l)*I(x.l)*.5;hi=sc_endpoint(x.h)*I(x.h)*.5
 return I(np.maximum(0,lo.l),np.minimum(1,hi.h+2e-15))

def calc(lo,hi):
 p=[I(lo[:,j],hi[:,j]) for j in range(4)]
 # cos/sin endpoints evaluated with conservative absolute elementary-function enclosure (replace libm for full proof)
 sin=[sin_box(x) for x in p]
 co=[sc_box(x) for x in p]
 cp=[sc_box(x,True) for x in p]
 tab=[]
 for k in range(4):
  rows={}
  for n in [-1,0,1]:
   u=p[k]+I(3.141592653589792,3.141592653589794)*(2*n)
   if n==0:b=co[k];dt=iv(0)
   else:
    b=2*sin[k]/u
    dt=8*(co[k]*(2*sin[k])**7/u**8-(2*sin[k])**8/u**9)
   rows[n]=(u,b**8,dt)
  tab.append(rows)
 t=co[0]**8*co[1]**8*co[2]**8*co[3]**8
 tp=8*(co[0]**7)*cp[0]*co[1]**8*co[2]**8*co[3]**8
 f=8*cp[0]/co[0]
 s=sumI([x.sq() for x in p]);r0=1+4*t.sq()/s
 v0=[2*t*x/s for x in p]
 y0=[2*t/s*((j==0)-2*p[0]*x/s) for j,x in enumerate(p)]
 va=[iv(0) for j in range(4)];ya=va.copy();dz=va.copy();dy=va.copy()
 # exploit u norm bounds and per-component reflection bound [-1,1] to tighten
 for alias in itertools.product([-1,0,1],repeat=4):
  if alias==(0,0,0,0):continue
  u,ts,dt=zip(*[tab[k][alias[k]] for k in range(4)])
  w=ts[0]*ts[1]*ts[2]*ts[3];dw=dt[0]*ts[1]*ts[2]*ts[3]
  ss=sumI([x.sq() for x in u]);ww=2*w/ss;dd=2*dw/ss
  for j in range(4):
   reflec=(j==0)-2*u[0]*u[j]/ss;reflec=I(np.maximum(-1,reflec.l),np.minimum(1,reflec.h))
   va[j]=va[j]+ww*u[j];ya[j]=ya[j]+ww*reflec
   dz[j]=dz[j]+dd*u[j];dy[j]=dy[j]+dd*reflec
 # alias tail weighted mass using conservative bounds per coordinate, p_hi.
 sn=np.stack([np.minimum(2,2*x.h+1e-14) for x in sin],axis=1);hi=hi+1e-14
 den=3.141592653589792
 def ztail(k):return (1.5**(-k)+1.5**(1-k)/(k-1))*(2*pi)**(-k)
 # |u|≥2π(|n|-.5), so omitted each axis n>=2
 # factor 2 for +/-; use denominator slightly reduced
 def st(k):return 2*(1.5**(-k)+1.5**(1-k)/(k-1))*(2*den)**(-k)
 at=sn**8*st(8);a1=2*(sn/den)**8;tot=1+a1+at
 ht=8*(hi[:,0]**7*st(8)+sn[:,0]**8*st(9))
 htot=ht+16*(hi[:,0]**7/den**8+sn[:,0]**8/den**9)
 mass=sum(at[:,j]*np.prod(tot[:,[k for k in range(4) if k!=j]],axis=1) for j in range(4))
 dm=ht*np.prod(tot[:,1:],axis=1)+sum(htot*at[:,j]*np.prod(tot[:,[k for k in range(1,4) if k!=j]],axis=1) for j in range(1,4))
 def widen(x,eps):return I(np.nextafter(x.l-eps*(1+1e-12),-np.inf),np.nextafter(x.h+eps*(1+1e-12),np.inf))
 va=[widen(x,2*mass/(3*den)) for x in va];ya=[widen(x,2*mass/(3*den)**2) for x in ya]
 dz=[widen(x,2*dm/(3*den)) for x in dz];dy=[widen(x,2*dm/(3*den)**2) for x in dy]
 v=[v0[j]+va[j] for j in range(4)];y=[y0[j]+ya[j] for j in range(4)]
 dr=2*dot(v0,va)+sumI([x.sq() for x in va])
 r=1+sumI([x.sq() for x in v])
 # denominator via reverse triangle and norm of primary, may improve
 va_norm=np.nextafter(np.sqrt(sumI([x.sq() for x in va]).h),np.inf)
 pnorm=np.nextafter(np.sqrt(s.h),np.inf)
 vv=(2*I(t.l)/I(pnorm)-I(va_norm)).l
 r_lower=(1+I(np.maximum(0,vv)).sq()).l
 r=I(np.maximum(r.l,r_lower),r.h)
 rat=1-dr/r
 ratio=rat.sq()
 pp=(8*t.sq()-16*t*tp*p[0])/(s+4*t.sq()).sq()
 # exact primary is positive, ratio nonnegative
 A=4*dot(y0,ya)+2*sumI([x.sq() for x in ya])+4*f*(dot(y0,va)+dot(ya,v0)+dot(ya,va))
 # bound primary y0·v0 exactly -2b v0_e, helps lower cross
 yv=-4*t.sq()*p[0]/s.sq()+dot(y0,va)+dot(ya,v0)+dot(ya,va)
 res=2*(pp*ratio+A/r.sq()+2*dot(y,dz)/r-4*dot(v,dz)*yv/r.sq()+2*dot(dy,v)/r)
 return res
# skip central small cube [0,pi/8]^4; prove analytically positive separately.
for N in [8,16,24,32]:
 ar=np.array(list(itertools.product(range(N),repeat=4)));ar=ar[np.max(ar,axis=1)>=N//8]
 lower=upper=0;mind=1000
 for j in range(0,len(ar),4000):
  lo=np.maximum(0,np.nextafter(ar[j:j+4000]*3.141592653589792/N,-np.inf));hi=np.nextafter((ar[j:j+4000]+1)*3.141592653589794/N,np.inf)
  res=calc(lo,hi);lower=np.nextafter(lower+math.fsum(res.l.tolist())/N**4,-np.inf);upper=np.nextafter(upper+math.fsum(res.h.tolist())/N**4,np.inf);mind=min(mind,res.l.min())
 print('Taylor split',N,lower,upper,mind,flush=True)
 if lower>0.0046:break

```

## 5. Dominated limit in fixed-L stationary ideal model

The coefficient above is the large-age limit under the fixed-L stationary source boundedness and exact cumulative transfer formulas in np-axial-stationary-endpoint-error-certificate-dec27.md. Here is a soft dominator that avoids claiming uniformity in primitive L. Width M=L^h. Cumulative normalized spin weights satisfy |w_M(u)|+|d_p w_M(u)|≤C∏_i(1+|r_i|)^−4 on the centered alias box u=p+2πr. This follows directly from sine quotient and its derivative: on a nonzero alias numerator bounded by one, M|sin(u/(2M))|≥c(1+|r_i|); quotient derivative numerator bounded and denominator derivative contributes another denominator power. Fine stationary I_f=P_++X_f and J_f=P_−−X_f have norm ≤CM/|u| (since |u|≤C M); coarse V_c R_c and P_+H_c have norm ≤C min(1,|p|) from stationary principal pole and smooth band ratio. Source derivative X_c^S bounded by alias series, and X_c†R_c bounded. Primitive C,Delta C have bounded fixed-L norms; the corresponding hard primitive aliases vanish as p1=u/M→0 because raw nonprincipal residues bounded and complementary output Q_{p1}P_− vanishes. The harmonic primitive C tends to specified Clifford Cν/(L), conditional covariance tends to L²/κ. These use fixed-L primitive soft Ward data, not an L→∞ claim.

Cumulative four-open endpoint norm therefore satisfies ||C_h/M||≤C min(1,|p|) W_r/|u|, similarly C_b. Its differentiated end has the same bound: derivative of scalar weight, derivative of coarse quadratic inverse and derivative of coarse projector have bounded product; each fine spin inverse contributes M/|u|. Native−phase correction uses Z0_f=O((|u|/M)^2) at soft momentum and bounded elsewhere, hence J_f Z0_f I_f uniformly bounded. The summed derivative term S_Z=Σ ss E Z0_f I_f obeys ||S_Z||≤C min(1,|p|)/M by weights ss=w/√M, E=(w/√M)V_cR_cJ_f, and summable Σ w²; the analogous H_Z same. The explicit 1/M factor from mark differentiation makes those terms vanish for fixed u after normalization. Also inherited primitive Delta C/M is suppressed by 1/M. Surviving endpoint coefficients are exactly the scalar free end derivatives displayed in asymptotic matrix script. Uniform dominator for normalized contracted integrand is C min(1,|p|)^2 Σ W_r²/|u|² times (1+|p|^-1), since phase projection Bminus bounded, Mplus=O(|p|^-1), Mplus' bounded. For primary alias the min(1,|p|)^2/|u|² ratio bounded; for nonprimary alias denominator bounded and W_r summable. Soft 1/|p| integrable in four dimensions. This proves passage to large-age scalar limit by dominated convergence **provided the exact bounded fixed-L primitive source input and cumulative graph normalization are used**. It supplies no numerical finite-age remainder constant; consequently positivity of limiting A_const implies sufficiently old age contributions positive, but not a quantitative age threshold or sign of all ages.
