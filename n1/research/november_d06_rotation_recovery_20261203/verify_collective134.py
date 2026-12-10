"""Exact finite ramp-box, scalar divided-difference, Chebyshev and endpoint
projection checks for R134. The actual angular integration and asymptotic
native-Wilson operator/Hessian estimates are analytical, not simulated here.
"""
from hashlib import sha1
from pathlib import Path
from fractions import Fraction as Q
from math import comb, factorial
from random import Random
import sympy as sp
here=Path(__file__).resolve().parent
pins={
 'compressed_gibbs_heatbath.md':('69cec95f49d52927e6a12e564e7cd27e2de68d43',),
 'actual_scalar_source_entropy.md':('ef917c7b875f30f4472b435d31505faea48424c1',),
 'root_score129.md':('52d5817e9d57e2a55b3b2a624fe75e8d13f90136',),
 'form_score129.md':('7f630b3ed6b99ca34f00316c66350e5af64b871c',),
 'observation_hessian133.md':('3d25529a605e121e014d93266f109938d5c48ca5',),
 'observation_hessian_review133.md':('1076a7df40f08dd34033e45dd55a41426332c449',),
 'actual_noise_localization.md':('5bfded6d3b6d93a0eddba199b4398323e53ac015',),
}
scope='n1/research/november_d06_rotation_recovery_20261203'
local=here.parent/'r133_leads/replay_repo'/scope
for name,(pin,) in pins.items():
    candidates=(here/name,local/name,here.parent/'r133_research'/name)
    b=next(p for p in candidates if p.is_file()).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin,name
# Native exact PR53 input, genuine repo-relative location or known immutable
# historical local replay. No matching content inferred from a filename.
native='n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md'
candidates=(here.parents[2]/native,here.parent/'r131_leads/historical'/native,
            here.parent/'r129_leads/replay_repo/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/strict_subpole_mass_derivatives/input/critical_mass_subpole_signed_chessboard.md')
b=next(p for p in candidates if p.is_file()).read_bytes()
assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()=='f2f17d338387bba7ef075c905fcffe116fae9151'
rng=Random(13417)
# Endpoint-margin arithmetic for angular thresholds. Exact rational threshold
# fixtures abstract their analytically established margins; no approximate acos.
margins=0
for n in range(1,21):
    for _ in range(10):
        delta=Q(rng.randrange(1,50),997)
        left=Q(rng.randrange(-100,100),113);right=left+4*delta
        hi=left-2*delta;lo=right+2*delta
        z=sum((Q(rng.randrange(-5,6),5)*delta/n for _ in range(n)),Q(0))
        assert -delta<=z<=delta and hi+z<=left and lo+z>=right
        margins+=1

# Analytic formula for convolving (x-threshold)_+ with n normalized equal
# boxes. The derivative formula (up to n) is exact truncated powers.
def pp(t,k):
    return max(t,0)**k if k>0 else int(t>0)
def averaged_hinge(t,threshold,h,n,j=0):
    k=n+1-j
    return sum((-1)**r*comb(n,r)*pp(t-threshold+n*h-2*r*h,k)
               for r in range(n+1))/( (2*h)**n * factorial(k))
def chi(t,a,b,h,n,j=0):
    v=(averaged_hinge(t,a,h,n,j)-averaged_hinge(t,b,h,n,j))/(b-a)
    return 1-v if j==0 else -v
ramp_checks=0
for n in range(1,9):
    a=Q(3,5);b=Q(2,3);delta=(b-a)/8;h=delta/n
    points=sorted({a-delta+(b-a+2*delta)*Q(i,80) for i in range(81)}
                  | {a-delta-1,b+delta+1})
    vals=[chi(t,a,b,h,n) for t in points]
    assert vals[0]==1 and vals[-1]==0 and all(0<=v<=1 for v in vals)
    assert all(x>=y for x,y in zip(vals,vals[1:]))
    for t in points:
        assert -1/(b-a)<=chi(t,a,b,h,n,1)<=0
        for j in range(1,n+1):
            assert abs(chi(t,a,b,h,n,j))<=h**(-j)
            # Box derivative commutes with averaging. Check exact difference
            # recurrence for every j>=1 while n>=2.
            if j<=n-1:
                assert chi(t,a,b,h,n,j)==(
                    chi(t+h,a,b,h,n-1,j-1)-chi(t-h,a,b,h,n-1,j-1))/(2*h)
            ramp_checks+=1
    assert chi(a-delta,a,b,h,n)==1 and chi(b+delta,a,b,h,n)==0
    assert all(chi(a-delta,a,b,h,n,j)==chi(b+delta,a,b,h,n,j)==0
               for j in range(1,n+1))

# Exact surrogate rational cutoff, not a numeric substitute for the actual
# angular clip. It exercises the same product-weight divided-difference
# guards at repetitions, zero, same/opposite signs and transition.
def f(s,u,derivative=False):
    if s<0:
        ans=f(-s,u,derivative)
        return ans if derivative else -ans
    if s<=u/4:return Q(0)
    if s>=3*u/4:return -1/s**2 if derivative else 1/s
    t=(s-u/4)/(u/2)
    v=3*t*t-2*t*t*t
    vp=(6*t-6*t*t)*2/u
    return vp/s-v/s**2 if derivative else v/s
dd=0
for u in [Q(1,3),Q(1,11),Q(1,47)]:
    ps=[Q(i,16)*u for i in range(-64,65)]
    vals=[f(s,u) for s in ps]
    w=[1/(abs(s)+u) for s in ps]
    for i,s in enumerate(ps):
        assert abs(vals[i])<=5*w[i]
        assert abs(f(s,u,True))<=100*w[i]**2
        for j,t in enumerate(ps):
            z=f(s,u,True) if s==t else (vals[j]-vals[i])/(t-s)
            assert abs(z)<=120*w[i]*w[j]
            if s*t<=0 and abs(s)+abs(t)>=u:
                assert (w[i]+w[j])/(abs(s)+abs(t))<=3*w[i]*w[j]
            dd+=1

# The even polynomial representation and endpoint-safe derivative bound.
# Exact rational evaluation at Chebyshev endpoint and interior grid.
x=sp.symbols('x');cheb=0
for k in range(1,29):
    T=sp.chebyshevt(k,x)
    assert sp.expand(T.subs(x,-x)-(-1)**k*T)==0
    coeffs=[sp.Poly(sp.diff(T,x,j),x).all_coeffs() for j in range(3)]
    for s in [Q(-1),Q(1)]+[Q(i,8) for i in range(-7,8)]:
        for j,cs in enumerate(coeffs):
            vv=Q(0)
            for c in cs:vv=vv*s+Q(int(c))
            assert abs(vv)<=k**(2*j)
            cheb+=1

# Exact finite posterior variance comparison and covariance endpoint identity.
# The observation is an arbitrary fixed finite channel; this tests the
# endpoint algebra, not the actual infinite-vector Gaussian-noise law.
def mean(p,v):return sum(a*b for a,b in zip(p,v))
def cov(p,f,g):return mean(p,[x*y for x,y in zip(f,g)])-mean(p,f)*mean(p,g)
def project(p,k,v):
    m=len(k[0]);u=[sum(p[i]*k[i][j] for i in range(len(p))) for j in range(m)]
    vals=[sum(p[i]*k[i][j]*v[i] for i in range(len(p)))/u[j] for j in range(m)]
    return u,vals
def obj(p,k,v,g):
    u,t=project(p,k,v)
    return mean(u,[2*a*b-b*b for a,b in zip(t,g)])
def rndprob(n):
    w=[rng.randrange(1,21) for _ in range(n)];return [Q(v,sum(w)) for v in w]
projection=0
for _ in range(128):
    p=rndprob(5);p2=rndprob(5);k=[rndprob(4) for i in p]
    f=[Q(rng.randrange(-4,5)) for i in p];g=[Q(rng.randrange(-4,5)) for i in p]
    f2=[v+Q(rng.randrange(-1,2),13) for v in f]
    g2=[v+Q(rng.randrange(-1,2),13) for v in g]
    for sign in (-1,1):
        v=[a+sign*b for a,b in zip(f,g)];v2=[a+sign*b for a,b in zip(f2,g2)]
        u,t=project(p,k,v);u2,t2=project(p2,k,v2)
        M=Q(9);assert all(abs(a)<=M for a in v+v2+t+t2)
        eps=3*M*M*sum(abs(a-b) for a,b in zip(p,p2))+2*M*sum(
            a*abs(b-c) for a,b,c in zip(p,v,v2))
        for test in [t,t2]+[[Q(rng.randrange(-9,10)) for _ in t] for j in range(7)]:
            lhs=obj(p,k,v,t)-obj(p,k,v,test)
            assert lhs==mean(u,[(a-b)**2 for a,b in zip(t,test)])>=0
            assert abs(obj(p,k,v,test)-obj(p2,k,v2,test))<=eps
            projection+=1
        assert abs(obj(p,k,v,t)-obj(p2,k,v2,t2))<=eps
    u,ft=project(p,k,f);uu,gt=project(p,k,g);assert u==uu
    residual=sum(u[j]*cov([p[i]*k[i][j]/u[j] for i in range(len(p))],f,g)
                 for j in range(len(u)))
    assert residual==cov(p,f,g)-cov(u,ft,gt)

print(f"PASS {len(pins)+1} authentic pins, {margins} endpoint margin fixtures, {ramp_checks} exact box-ramp derivatives, {dd} scalar divided-difference guards, {cheb} Chebyshev endpoint/derivative checks, {projection} finite bounded projection tests, 128 conditional endpoint covariance identities.")
