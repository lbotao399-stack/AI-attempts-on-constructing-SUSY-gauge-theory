"""Independent rational-algebra controls, not a Wilson calculation or an H3 proof."""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod
from hashlib import sha1
from pathlib import Path
base=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
pins={'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
      'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
      'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767',
      'near_angular_window.md':'42dd68ec970da91dcce4d638c9515416465b43cd',
      'mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424'}
for name,val in pins.items():
    b=next(p for p in (base/name,base.parent/'r138_leads/replay_repo'/scope/name) if p.exists()).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()==val
# Character (Molien) projector trace via signed cycle determinant.
# Subtract r^2 times degree-(j-2) invariants to recover spherical-harmonic counts.
D=6;tots=[0]*(D+1); groupn=0
for p in permutations(range(4)):
    sgn=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
    for ss in product((-1,1),repeat=4):
        if sgn*prod(ss)!=1:continue
        groupn+=1; rem=set(range(4)); co=[1]+[0]*D
        while rem:
            i=next(iter(rem));cycle=[]
            while i in rem:
                rem.remove(i);cycle.append(i);i=p[i]
            k=len(cycle); eps=prod(ss[i] for i in cycle)
            # multiply formal generating series by 1/(1-eps*z^k)
            for j in range(k,D+1):co[j]+=eps*co[j-k]
        tots=[a+b for a,b in zip(tots,co)]
dims=[F(i,groupn) for i in tots]
assert groupn==192 and dims==[1,0,1,0,2,0,3]
assert [d-(dims[j-2] if j>=2 else 0) for j,d in enumerate(dims)]==[1,0,0,0,1,0,1]
# Stricter-cutoff remainder is genuinely degree 6 for some smooth test:
# 6th-degree invariant harmonic (axial average need not vanish absent new receipt).
# Finite-speed discrete positive-contraction proxy for d* d heat.
n=16;q=[1,2,-1]+[0]*13
S=lambda v:[(F(v[i-1])+2*v[i]+v[(i+1)%n])/4 for i in range(n)]
T=lambda v,h:[v[(i+h)%n] for i in range(n)]
inner=lambda x,y:sum(a*b for a,b in zip(x,y))
C=[inner(q,T(q,i)) for i in range(n)]
walk=C[:];checks=0; negatives=0
for m in range(1,5):
    walk=S(walk); K=[v-w for v,w in zip(C,walk)]
    negatives+=sum(a<0 for a in K)
    for i,v in enumerate(K):
        if min(i,n-i)>m+2:assert v==0
    for j in range(1,22):
        x=[F(((i*i+5*j*i+j*j)%(3*j+7))-j, j) for i in range(n)]
        u=[sum(x[h]*q[(i+h)%n] for h in range(n)) for i in range(n)]
        Su=u[:]
        for _ in range(m): Su=S(Su)
        price=inner(u,u)-inner(u,Su)
        assert price==sum(x[h]*x[l]*K[(l-h)%n] for h,l in product(range(n),repeat=2))
        assert 0<=price<=m*(inner(u,u)-inner(u,S(u)))
        checks+=1
assert negatives>0
# Power balance from independent generic test rank j, r=a^-alpha beta^-b.
# a^-2 (a*r)^j times Hodge time ~r², vs separately priced pressure envelope.
for j,al,be in [(4,F(1,3),F(1,2)),(6,F(1,2),F(2,3))]:
    assert j-2-(j+2)*al==0 and j-2-j*be==0
    b=F(15,16*j)
    assert F(15,16)-j*(b+F(1,19))==-F(j,19)
    assert 2*be in (1,F(4,3)) and 2*al in (1,F(2,3))
    for ln in (1,F(1,2)): # a=N^-ln up to fixed factors
        assert 0<ln*al<1 and 0<ln*be<1 and 0<ln*(1-al) and 0<ln*(1-be)
print(f'source pins {len(pins)}; signed-cycle character {groupn} elements through degree {D}; '
      f'{checks} same-source positive convolution bounds, {negatives} negative entries; two clocks/two jet prices pass')
# Bounded sine source: exact odd Hermite-chaos covariance coefficients with
# the common e^(-alpha² sigma²) factor suppressed. The linear coefficient
# is exactly x; the full higher-chaos remainder is bounded by |x|³/3
# for |x|<=1 (infinite tail bounded geometrically by ratio <=1/20).
from math import factorial
ch=0
for x in (F(i,20) for i in range(-20,21)):
    s=sum(x**j/factorial(j) for j in range(1,12,2))
    tail=F(20,19)*abs(x)**13/factorial(13)
    assert abs(s-x)+tail<=abs(x)**3/F(3)
    ch+=1
# All physical prices of Gaussian contact example and bounded-source correction.
gp=0
for m,t in product((2,3,5,7,11),range(1,8)):
    a=F(1,m**2);t=F(t*m**2,1);alpha2=1/(a*a*t**3)
    assert alpha2<=a and a*a*t**3*alpha2==1
    assert alpha2**3/a**2<=a and a*a*t*t*alpha2==1/t
    assert a**4*t**4*alpha2==a*a*t
    gp+=1
print(f'bounded-source odd-chaos Taylor envelope {ch}; Gaussian physical-power identities {gp}')
