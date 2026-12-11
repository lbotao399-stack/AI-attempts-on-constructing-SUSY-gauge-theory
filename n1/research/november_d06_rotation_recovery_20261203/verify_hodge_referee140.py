"""Independent rational guards, not simulations of the interacting Wilson law."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial, prod
from collections import Counter
from pathlib import Path
from hashlib import sha1

D=Path(__file__).resolve().parents[1]/'r139_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203'
pins={
'hodge139.md':'7951a9720f66e1c92a2437038609ba90fe35262b','hodge_review139.md':'6d5aad00d5847d926b03b47ca105660880556aa8','shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767','clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4','collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96','near_angular_window.md':'42dd68ec970da91dcce4d638c9515416465b43cd','mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424'}
for f,ref in pins.items():
    b=next(p for p in (Path(__file__).resolve().with_name(f),D/f) if p.is_file()).read_bytes()
    assert sha1(b'blob %d\0'%len(b)+b).hexdigest()==ref

def orbit(v):
    multi=Counter()
    for p in permutations(range(4)):
        sg=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        for sig in product((1,-1),repeat=4):
            if prod(sig)==sg: multi[tuple(sig[i]*v[p[i]] for i in range(4))]+=1
    assert sum(multi.values())==192
    return multi
x,y=orbit((2,0,0,0)),orbit((1,1,1,1))
assert len(x)==8 and set(x.values())=={24} and len(y)==16 and set(y.values())=={12}
def coeff(c,e):
    d=sum(e)
    if d%2:return Q(0)
    return Q((-1)**(d//2)*sum(mult*prod(vv**ee for vv,ee in zip(v,e)) for v,mult in c.items()),
             192*prod(factorial(ee) for ee in e))
jets=0
for e in product(range(7),repeat=4):
    if sum(e)>5:continue
    theo=Q(1,8) if max(e)==4 and sum(e)==4 else -Q(1,4) if sorted(e)==[0,0,2,2] else 0
    assert coeff(x,e)-coeff(y,e)==theo;jets+=1
assert coeff(x,(6,0,0,0))!=coeff(y,(6,0,0,0)) # remainder generally not 8th order

# Reversible, nonuniform and NOT diagonal on our observable. All three
# off-diagonal conductances differ; this is not the author's lazy torus fixture.
pi=(Q(1,6),Q(2,6),Q(3,6))
cond={(0,1):Q(1,72),(0,2):Q(2,72),(1,2):Q(5,72)}
T=[[Q(0) for j in range(3)] for i in range(3)]
for (i,j),w in cond.items(): T[i][j]=w/pi[i]; T[j][i]=w/pi[j]
for i in range(3): T[i][i]=1-sum(T[i]); assert T[i][i]>=Q(1,2)
def dot(v,w):return sum(a*b for a,b in zip(v,w))
def action(v,k):
    for _ in range(k):v=tuple(dot(row,v) for row in T)
    return v
for i,j in product(range(3),repeat=2):assert T[i][j]*pi[i]==T[j][i]*pi[j]
cases=0
for raw in ((2,5,-1),(-3,7,4),(1,-1,3)):
    m=dot(raw,pi);g=tuple(q-m for q in raw);assert m!=0 and dot(g,pi)==0
    for s,t in ((0,1),(2,5),(1,7),(9,12)):
        v=tuple(a-b for a,b in zip(action(g,s),action(g,t)))
        assert dot(pi,v)==0
        ref=dot(tuple(a*b for a,b in zip(pi,g)),v)
        assert ref>0
        # Dwell-bias density 1+e*x+e^2*x^2 is exp(F_e) for real F_e.
        # Its derivative has a nonzero base-normalizer contribution.
        for e in map(Q,('1/500','-1/250','1/1000','1/10000')):
            tilt=tuple(1+e*q+e**2*q*q for q in raw)
            z=dot(tilt,pi); rho=tuple(a/z for a in tilt)
            assert z!=1 and z>Q(1,2)
            err=tuple(a-1-e*u for a,u in zip(rho,g))
            obs=dot(tuple(a*b for a,b in zip(pi,rho)),v)/e
            assert obs-ref==dot(tuple(a*b for a,b in zip(pi,err)),v)/e
            assert max(map(abs,err))<200*e**2
            assert abs(obs-ref)<=200*abs(e)*max(map(abs,v))
            cases+=1

# Translational cosine normalization via Fourier coefficient extraction,
# using group ring pair matching (exact, no trig or floating arithmetic).
modes=0
for N in (10,14,18,22,32,48):
    for n in range(1,N//4):
        A=(2*n,0,0,0);D=(n,)*4
        assert sum(i*i for i in A)==sum(i*i for i in D)
        for k in (A,D):
            assert any(2*j%N for j in k)
            signs=[(s,h) for s,h in product((-1,1),repeat=2) if all((s+h)*j%N==0 for j in k)]
            assert signs==[(-1,1),(1,-1)] # sqrt(2/V) normalization exactly cancels
            modes+=1
print(f'authentic_pins={len(pins)} orbit_monomials={jets} nonzero_sixth=1 reversible_release_cases={cases} real_mode_normalizations={modes}')
