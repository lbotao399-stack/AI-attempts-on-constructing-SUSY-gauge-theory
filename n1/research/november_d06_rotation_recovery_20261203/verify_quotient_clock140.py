"""Exact finite checks of conditional projection, covering metric and path-price
algebra. They are not a numerical simulation or a proof of diffusion Girsanov."""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as Q
from itertools import product
from math import prod
import sympy as S
here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
root=here.parents[2] if here.name==scope.name else here.parent/'r140_leads/replay_repo'
pins={
'local_center_decoder_candidate.md':'fee7d7d66e272429b4f7a2557150679673f9e5ca',
'local_center_decoder_six_addendum.md':'53ddfa58f3a6b9f34b19417ddf257e09ac2eb2ff',
'local_center_decoder_six_review.md':'e102bada4dee5e016d8f5d53238461de33282925',
'center_quotient_covariant_transport.md':'cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9',
'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'capped_source_trace135.md':'754a39db6bee776b6476764634c341c3329efa33',
'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767',
'hodge139.md':'7951a9720f66e1c92a2437038609ba90fe35262b',
'n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md':'f2f17d338387bba7ef075c905fcffe116fae9151',
'n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_all_ap_reflection.md':'be98d82487246de323997d672db2f502a037ea08',
}
for n,h in pins.items():
    path=root/(n if '/' in n else scope/n)
    b=path.read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,n
# Exact differentiable finite fibers, each coordinate independently
# weighted; the conditional quotient score is NOT the decoder score.
y=S.symbols('y',real=True)
fiber=0
for b in range(1,10):
    weights=[(y+i)**2+b+i+1 for i in range(1,6)]
    z=sum(weights)
    score=[S.diff(w,y)/w for w in weights]
    mean=sum(w*s for w,s in zip(weights,score))/z
    assert S.simplify(mean-S.diff(z,y)/z)==0
    for t in [S.Rational(-3,2),S.Rational(1,7),S.Rational(4,3)]:
        p=[w.subs(y,t)/z.subs(y,t) for w in weights]
        v=[s.subs(y,t) for s in score]
        m=sum(a*x for a,x in zip(p,v))
        for d in [S.Rational(1,2),S.Rational(-1,7),S.Rational(4,5)]:
            p1=sum(a*(x-d)**2 for a,x in zip(p,v))
            p2=sum(a*(x-m)**2 for a,x in zip(p,v))+(m-d)**2
            assert p1==p2 and p2>=0
            fiber+=1
# Local isometric quotient toy circle: y=2x, inherited metric
# (dy/2)^2, hence Delta=4 d_y². This verifies metric factors, not SO(3)
# probability or higher-dimensional geometry.
x=S.symbols('x',real=True)
cover=0
for f in (S.sin(y),S.cos(2*y),S.sin(3*y)+S.cos(y)):
    for L in (S.sin(y),S.cos(2*y),S.cos(y)**2):
        lf=4*(S.diff(f,y,2)+S.diff(L,y)*S.diff(f,y))
        z=f.subs(y,2*x);w=L.subs(y,2*x)
        assert S.simplify(S.diff(z,x,2)+S.diff(w,x)*S.diff(z,x)-lf.subs(y,2*x))==0
        cover+=1
# Finite path chain-rule control: relative-entropy coefficients for logs
# of individual transition ratios, same initial law. Reference P
# stationary; Q can be nonstationary. Avoid numerical logarithms.
P=[[Q(3,4),Q(1,4)],[Q(1,2),Q(1,2)]]
D=[[Q(1,3),Q(2,3)],[Q(5,6),Q(1,6)]]
mu=[Q(2,3),Q(1,3)]
assert [sum(mu[i]*P[i][j] for i in range(2)) for j in range(2)]==mu
assert [sum(mu[i]*D[i][j] for i in range(2)) for j in range(2)]!=mu
paths=0
for t in range(1,8):
    count=[[Q(0),Q(0)],[Q(0),Q(0)]]
    mass=Q(0)
    for w in product(range(2),repeat=t+1):
        v=mu[w[0]]*prod(P[i][j] for i,j in zip(w,w[1:]))
        mass+=v
        for i,j in zip(w,w[1:]):count[i][j]+=v
    assert mass==1
    assert count==[[t*mu[i]*P[i][j] for j in range(2)] for i in range(2)]
    paths+=1
# Finite nonstationary response control: same base path and weighted
# perturbation at its own initial state. No division of two independent
# TV errors; exactly the centered ratio multiplies one bounded test.
response=0
for mat in (P,D):
    for t in range(1,7):
      for e in (Q(1,9),Q(1,17),Q(1,100)):
        rho=[1+e,1-2*e]   # E_mu rho = 1
        assert sum(a*b for a,b in zip(mu,rho))==1
        h=[Q(1),Q(-2)]
        base=pert=weighted=Q(0)
        for w in product(range(2),repeat=t+1):
            v=mu[w[0]]*prod(mat[i][j] for i,j in zip(w,w[1:]))
            base+=v*h[w[-1]]
            pert+=rho[w[0]]*v*h[w[-1]]
            weighted+=v*(rho[w[0]]-1)/e*h[w[-1]]
        assert (pert-base)/e==weighted
        response+=1
# All-mass physical compact price and quartic guard; exact rational
# integer values of N and reciprocal a. t=N² worst case.
prices=0
for N in (16,36,100,144,400):
    V=N**4
    for a in (Q(1,N),Q(1,S.integer_nthroot(N,2)[0])):
        t=N*N
        tv=Q(N**3,N**12)   # sqrt(tV) exp(-3β) at K=1
        assert a**(-6)*tv<=Q(1,N**3)
        for r in (Q(1),Q(1,2)/a,Q(1)/a):
            assert a*a*r**8*tv<=a**(-6)*tv
            prices+=1
print(f'{len(pins)} immutable pins; {fiber} conditional score/projection checks, {cover} quotient metric checks, {paths} stationary-forward path likelihood count identities, {prices} physical/quartic guard prices, {response} centered finite response identities')
