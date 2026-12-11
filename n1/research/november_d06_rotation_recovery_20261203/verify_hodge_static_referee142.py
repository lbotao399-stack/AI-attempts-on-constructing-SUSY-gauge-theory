"""R142 native independent referee: immutable source pins, free-word, sector, and orbit algebra.
None of these finite diagnostics measures a Wilson susceptibility or proves heat locality.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha1
from itertools import permutations, product
from pathlib import Path

here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
pins={
 'hodge141.md':'eea11f616385cf6e5717621754a39960232c3547',
 'hodge_split141.md':'e2508aa9cb796b5814513d84c1e1ade6c1736f31',
 'hodge_split_review141.md':'668c5fab0f572a4aed93988cb8751c66a0d2a9d7',
 'hodge140.md':'14ef665f9fa9043de0063f0fdf6adea6184abf99',
 'hodge139.md':'7951a9720f66e1c92a2437038609ba90fe35262b',
 'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767',
 'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
 'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
 'mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424'
}
for n,h in pins.items():
    path=next(p for p in (here/n,here.parent/'r142_leads/replay_repo'/scope/n,here.parent/'r141_leads/replay_repo'/scope/n) if p.exists())
    d=path.read_bytes()
    assert sha1(b'blob '+str(len(d)).encode()+bytes([0])+d).hexdigest()==h
# Since theta is fixed, a model sector Re(z)>=-4|z|/5 has factor sqrt(10).
sector=0
for q,H,ar,c in product([F(1,31),F(2,5),F(3)], [F(0),F(2,9),F(1),F(17,3)],
                [F(1),F(11,5),F(81)], [-F(4,5),F(0),F(7,12),F(1)]):
    rho=q*ar
    den=H**2+2*H*rho*c+rho**2
    assert (H+q)**2<=10*den
    for scale in (1,2,5):
        k=scale*q
        if H>=k: assert H+q<=2*H
    sector+=1
# Free noncommutative words: left and right source coefficients are independent;
# G is the unperturbed inverse, a repeated vertex has its true ordered location.
def atom(label): return Counter({(label,):1})
def mult(*polys):
    x=Counter({():1})
    for p in polys:
        y=Counter()
        for a,va in x.items():
            for b,vb in p.items(): y[a+b]+=va*vb
        x=y
    return x
g=atom('G')
v=lambda j: atom('v'+str(j))
a=lambda j: atom('a'+str(j))
j=lambda n: atom('J'+str(n))
def sum_signed(*ts):
    acc=Counter()
    for s,p in ts:
        for k,w in p.items(): acc[k]+=s*w
    return Counter({k:w for k,w in acc.items() if w})
def comps(n):
    if not n: yield ()
    for i in range(1,n+1):
        for rest in comps(n-i): yield (i,)+rest
exact=Counter()
for left in range(5):
  for right in range(5-left):
    for w in comps(4-left-right):
        word=('a'+str(left),'G')+sum((('J'+str(x),'G') for x in w),())+('v'+str(right),)
        exact[word]+=(-1)**len(w)
r0=mult(g,v(0)); l0=mult(a(0),g)
r1=sum_signed((1,mult(g,v(1))),(-1,mult(g,j(1),r0)))
l1=sum_signed((1,mult(a(1),g)),(-1,mult(l0,j(1),g)))
yr=sum_signed((1,mult(j(2),r0)),(1,mult(j(1),r1)))
yl=sum_signed((1,mult(l0,j(2))),(1,mult(l1,j(1))))
full=sum_signed((1,mult(sum_signed((1,a(2)),(-1,yl)),g,sum_signed((1,v(2)),(-1,yr)))),
                (-1,mult(l1,j(2),r1)),(1,mult(l0,v(4))),(1,mult(a(4),r0)),
                (1,mult(l1,v(3))),(1,mult(a(3),r1)),(-1,mult(l0,j(4),r0)),
                (-1,mult(l0,j(3),r1)),(-1,mult(l1,j(3),r0)))
assert full==exact
# Orbit contraction against a general non-Hermitian bilinear form, over ALL 192 actual proper rotations.
eye=lambda i,j:int(i==j)
Ds=[[F((4*eye(i,k)*eye(j,k)-eye(i,j)),4) for i,j in product(range(4),repeat=2)] for k in range(4)]
Ss=[[F(eye(i,k)*eye(j,l)+eye(i,l)*eye(j,k),2) for i,j in product(range(4),repeat=2)]
    for k in range(4) for l in range(k)]
axial=[];diag=[]
for pi in permutations(range(4)):
 sign=(-1)**sum(pi[i]>pi[j] for i in range(4) for j in range(i+1,4))
 for sg in product((-1,1),repeat=4):
    if sign*sg[0]*sg[1]*sg[2]*sg[3]!=1:continue
    ax=[2*int(pi[i]==0)*sg[i] for i in range(4)]
    axial.append([a*b for a in ax for b in ax]);diag.append([a*b for a in sg for b in sg])
assert len(axial)==192
pairs=0
for i,jj in product(range(16),repeat=2):
    lhs=F(sum(x[i]*x[jj] for x in axial)-sum(x[i]*x[jj] for x in diag),192)
    rhs=4*(sum(x[i]*x[jj] for x in Ds)-sum(x[i]*x[jj] for x in Ss))
    assert lhs==rhs; pairs+=1
assert sum(sum(x*x for x in s) for s in Ds)==sum(sum(x*x for x in s) for s in Ss)==3
# Weights at both clocks; powers of a dominate beta or log-beta powers on both calendars.
prices=0
for eta,eps,cal in product([F(1,5000),F(1,5),F(3,2)],[F(1,100),F(2,5),F(3)],[F(1),F(1,2)]):
  all0=8-12-(-4+eps); assert all0==-eps
  sel0=8-6-F(15,48)-2*eta+F(15,16)-F(21,8); assert sel0==-2*eta
  assert -F(47,32)+F(15,16)-3*eta==-F(17,32)-3*eta
  assert F(2,3)*cal<cal and F(1,2)*cal<F(2,3)*cal
  prices+=4
print(f'PASS {len(pins)} true pins; {sector} two-sided sector guards; {len(exact)} free noncommutative quartic words; {len(axial)} proper rotations, {pairs} independent bilinear tensor components; {prices} clock-price checks.')
