from free import *
from itertools import product
m0=F(-1,1259712); n=18
def mom(k,inc):
 return weak(k) if inc else P(haarMoment(k))
def wj(j,inc):
 ans=P(0)
 for l in range(j+1):ans=plus(ans,sc(mom(2*l,inc),(-1)**l*comb(j,l)))
 return ans
def NC(inc):
 return plus(plus(wj(0,inc),sc(mul(alpha,wj(1,inc)),2)),mul(sq(alpha),wj(2,inc)))
c=div(NC(True),NC(False))
# Original six independent staples: note the +/- spatial direction has the same
# relative temporal neighbor quaternion inverse after orienting the plaquette with q forward.
pts={(j,s):tuple(s if i==j else 0 for i in range(3)) for j,s in product(range(3),(-1,1))}
assert len(set(pts.values()))==6
centers={q:(-1 if s==1 else 1) for (j,s),q in pts.items()}
assert sum(centers.values())==0
t=F(1,10**6)
p=(F(-1)*(1-t*t)/(1+t*t),2*t/(1+t*t),F(0),F(0))
assert sum(x*x for x in p)==1
# In x=q0 and quaternion q1 axes the rotated vector's parallel/perpendicular ratio is t.
kpar,kperp=8*(p[0]+1),8*p[1]
assert kpar/kperp==t
# Native free full D inv: |sin(p_t)|≥sin(pi/18)>.17 ⇒ norm<6.
assert max(abs(kap[0]),abs(kap[1]))<F('.016')
Dinv=F(6)+F(6)**2*2/(1-F('.032'))
assert Dinv<100
# Below prefactors use conservative norm 200.
eps=200*4*t
pflo,pfhi=(1-eps)**6,(1+eps)**6
T=16*t
def expu(x,k=24):
 s=sum(x**j/factorial(j) for j in range(k+1))
 return s+x**(k+1)/factorial(k+1)/(1-x/(k+2))
# A common e^±16t likelihood tilt tolerance.
a=(pflo/expu(T),pfhi*expu(T))
q= (c[0]*a[0]/a[1],c[1]*a[1]/a[0])
assert q[0]>F('.018') and v[1]<F('1e-19') and q[0]/v[1]>10**18
# Nonzero Haar neighborhood around this actual exterior:
# perturb ALL exterior links by chord δ, keeping q free. Norm D difference <=16δ,
# whole determinant exponent half matrix dim. |Polyakov scalar change|≤17δ.
dc=F(1,10**13); Nd=12*n**4
rho=200*16*dc
# Shrink weak x band by 17δ. Conditional integrand loses at most exp(T)*pfhi*4*17δ
# because baseline p(x)≤1 and normalized S3 density <1 at every x, both endpoints.
shrink_loss=4*17*dc*a[1]/(a[0]*NC(False)[0])
# One q-dependent Wilson action perturbation: six true staples, each 3 external factors.
tail=144*dc
# avoid monstrous exact powers in arithmetic: Bernoulli lower ratios.
k=Nd//2
ratlow=(1-k*rho)**2/expu(2*tail)
assert ratlow>F('.999')
openlo=(q[0]-shrink_loss)*ratlow
assert openlo>F('.018')
print(json.dumps(dict(native_N=18,m=str(m0),center_cancelled_probability=list(map(float,c)),misaligned_polynomial_perturbation_t=str(t),gauge_vector_parallel=float(kpar),gauge_vector_perpendicular=float(kperp),parallel_perp_ratio=float(t),uniform_s_min_gt=.005,misaligned_signed_conditional_weak_interval=list(map(float,q)),positive_Haar_exterior_chord_radius=str(dc),all_exteriors_in_radius_weak_lower=float(openlo),ambient_weak_probability=False,magnetic_T_traces_measured=False),indent=2))
