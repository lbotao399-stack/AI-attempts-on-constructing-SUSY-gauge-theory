#!/usr/bin/env python3
"""Exact finite audit of FU01 boundary-channel identities, not a gauge integral."""
from fractions import Fraction as F
from itertools import product
import json

Z=(0,0); O=(1,0); I=(0,1)
def ca(a,b): return (a[0]+b[0],a[1]+b[1])
def cn(a): return (-a[0],-a[1])
def cm(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cs(a,x): return (a[0]*x,a[1]*x)
def zero(n=4): return [[Z for _ in range(n)] for _ in range(n)]
def eye(n=4):
    a=zero(n)
    for i in range(n): a[i][i]=O
    return a
def ma(a,b): return [[ca(x,y) for x,y in zip(ar,br)] for ar,br in zip(a,b)]
def mn(a): return [[cn(x) for x in row] for row in a]
def ms(a,x): return [[cs(y,x) for y in row] for row in a]
def mm(a,b):
    n=len(a); c=zero(n)
    for i,j,k in product(range(n),repeat=3):
        c[i][j]=ca(c[i][j],cm(a[i][k],b[k][j]))
    return c
def tr(a):
    q=Z
    for i in range(len(a)):q=ca(q,a[i][i])
    return q
def trans(a):return [list(x) for x in zip(*a)]
pauli=[[[Z,O],[O,Z]],[[Z,cn(I)],[I,Z]],[[O,Z],[Z,cn(O)]]]
g0=zero()
for i,s in enumerate([1,1,-1,-1]):g0[i][i]=(s,0)
gamma=[g0]
for s in pauli:
    g=zero()
    for a,b in product(range(2),repeat=2):
        g[a][b+2]=cm(I,s[a][b])
        g[a+2][b]=cn(cm(I,s[a][b]))
    gamma.append(g)
charge=zero();eps=[[Z,O],[cn(O),Z]]
for a,b in product(range(2),repeat=2):
    charge[a][b+2]=eps[a][b];charge[a+2][b]=eps[a][b]
assert trans(charge)==mn(charge)
clifford=0
for a,b in product(range(4),repeat=2):
    assert ma(mm(gamma[a],gamma[b]),mm(gamma[b],gamma[a]))==ms(eye(),2*(a==b))
    clifford+=1
for g in gamma:
    assert mm(trans(g),charge)==mn(mm(charge,g))
planes=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
source_entries=0
for a,b in planes:
    plane=mm(gamma[a],gamma[b])
    if a==0:
        assert mm(plane,g0)==mn(gamma[b])
        assert mm(g0,plane)==gamma[b]
    else:
        assert mm(plane,g0)==mm(g0,plane)
    source_entries+=16
readout_checks=0
for row,col,unit in product(range(4),range(4),[O,I]):
    a=zero();a[row][col]=unit
    assert tr(mm(charge,mm(g0,a)))==tr(mm(mm(charge,g0),a))
    assert tr(mm(mm(charge,g0),mm(g0,a)))==tr(mm(charge,a))
    readout_checks+=2

class P:
    def __init__(self,value=0):
        if isinstance(value,P):self.d=dict(value.d)
        elif isinstance(value,dict):self.d={k:F(v) for k,v in value.items() if v}
        else:self.d={} if not value else {():F(value)}
    @staticmethod
    def var(name):return P({(name,):F(1)})
    def __add__(self,other):
        other=P(other);out=dict(self.d)
        for k,v in other.d.items():out[k]=out.get(k,F(0))+v
        return P(out)
    __radd__=__add__
    def __neg__(self):return P({k:-v for k,v in self.d.items()})
    def __sub__(self,other):return self+-P(other)
    def __rsub__(self,other):return P(other)+-self
    def __mul__(self,other):
        other=P(other);out={}
        for a,x in self.d.items():
            for b,y in other.d.items():
                k=tuple(sorted(a+b));out[k]=out.get(k,F(0))+x*y
        return P(out)
    __rmul__=__mul__
    def __eq__(self,other):return self.d==P(other).d

labels=list(product("EB",[-2,-1,1,2],[-2,-1,1,2]))
ep=[P.var("ep_"+str(j)) for j in range(len(labels))]
em=[P.var("em_"+str(j)) for j in range(len(labels))]
total=P()
for a,b in product(range(len(labels)),repeat=2):
    kab=2*(em[a]*ep[b]-ep[a]*em[b])
    kba=2*(em[b]*ep[a]-ep[b]*em[a])
    assert kab+kba==0
    if a==b:assert kab==0
    total+=kab
assert total==0
assert 2*(sum(em)*sum(ep)-sum(ep)*sum(em))==0

e1,e2,b1,b2=[P.var(x) for x in ["e1","e2","b1","b2"]]
t1,t2=e2,e1;s1,s2=b2-e2,b1-e1
assert s2*t1-s1*t2==b1*e2-b2*e1
eplus,eminus=(e2+e1)*F(1,2),(e2-e1)*F(1,2)
bplus,bminus=(b2+b1)*F(1,2),(b2-b1)*F(1,2)
assert s2*t1-s1*t2==2*(bplus*eminus-bminus*eplus)
sp,sm=(s2+s1)*F(1,2),(s2-s1)*F(1,2)
tp,tm=(t2+t1)*F(1,2),(t2-t1)*F(1,2)
assert s2*t1-s1*t2==2*(sm*tp-sp*tm)

gp,gm,dp,dm=[P.var(x) for x in ["gp","gm","dp","dm"]]
c1,c2=gp-gm,gp+gm
d1,d2=dp-dm,dp+dm
assert c1*d1-c2*d2==-2*(gp*dm+gm*dp)
A=2*dp*dm
assert A-A==0
assert A!=0 and A+A!=0

eta=F(1,100);dp0=-F(3,7);dm0=-F(5,11)
fixtures=0
for xp,xm in product([-eta,F(0),eta],repeat=2):
    dsp,dsm=dp0+xp,dm0+xm
    assert dsp<0 and dsm<0
    value=2*dsp*dsm
    assert value>eta and value-value==0
    lower=2*(-dp0-eta)*(-dm0-eta)
    upper=2*(-dp0+eta)*(-dm0+eta)
    assert lower<=value<=upper
    fixtures+=1
# These rational numbers are algebra fixtures only; they are never physical data.
rates={"kappa":F(-1,3),"source_error":F(-1),"projected_EE_derivative":F(-1,3),
       "positive_cancelling_pair":F(-2,3),"numerator_error":F(-4,3)}
assert rates["source_error"]-rates["projected_EE_derivative"]==F(-2,3)
assert rates["positive_cancelling_pair"]-rates["numerator_error"]==F(2,3)
print(json.dumps({
    "status":"pass","arithmetic":"Gaussian integers and exact rational polynomials",
    "clifford_relations":clifford,"source_clifford_entries":source_entries,
    "original_readout_swap_checks":readout_checks,"boundary_probe_labels":len(labels),
    "ordered_layer_history_pairs":len(labels)**2,"positive_interval_algebra_fixtures":fixtures,
    "rates_in_mu":{k:str(v) for k,v in rates.items()},
    "negative_controls":["dropping compensating term leaves a false positive",
                         "same-sign addition does not cancel"],
    "original_gauge_integrals_evaluated":0,"physical_endpoint_signs_certified":0,
    "scope":"exact finite identities only; physical positivity/rates use separately pinned analytic theorem"
},indent=2,sort_keys=True))
