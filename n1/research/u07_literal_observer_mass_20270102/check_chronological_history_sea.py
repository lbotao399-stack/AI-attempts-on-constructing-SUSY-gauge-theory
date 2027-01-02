"""Exact finite toy pushforward of normalized label/noise laws.
This illustrates the measure identity, not a SU(2) fitted history.
"""
from collections import defaultdict
from itertools import product
from fractions import Fraction as F

ref=(F(1,3),)*3
eta=(F(1,2),F(1,3),F(1,6))

def site_rule(x):
    if x==0: # minimum: preserve ignored reference label
        return ref,lambda tag: 1
    eligible={0,1} if x==1 else {1,2}
    p=tuple(F(1,len(eligible)) if i in eligible else F(0) for i in range(3))
    return p,lambda tag:tag%2 # potentially coincident outputs

def bond_rule(x,frame):
    if (x+frame)%3==0:
        return ref,lambda tag:frame
    return eta,lambda tag:(frame+tag//2)%3

def interval_pick(p,u):
    lo=F(0)
    for i,pi in enumerate(p):
        if lo<=u<lo+pi:return i
        lo+=pi
    raise AssertionError

def direct_step(x):
    out=defaultdict(F)
    ps,frame=site_rule(x)
    for a in range(3):
        pb,predictor=bond_rule(x,frame(a))
        for b,v in product(range(3),repeat=2):
            Q=predictor(b)
            # Preserve both original labels; same predictor shared by
            # two occurrences and same physical coarse bond.
            raw=(v+Q)%3
            rec=(a,b,v,Q,Q,raw)
            # Original reference tag likelihood p/r with unchanged
            # reference mass. Noise Haar-translate has density 3*eta.
            weight=ref[a]*(ps[a]/ref[a])*ref[b]*(pb[b]/ref[b])*F(1,3)*(3*eta[v])
            out[rec]+=weight
    return {k:v for k,v in out.items() if v}

def push_step(x):
    out=defaultdict(F)
    ps,frame=site_rule(x)
    for u1,u2,u3 in product(range(6),repeat=3):
        a=interval_pick(ps,F(2*u1+1,12))
        pb,predictor=bond_rule(x,frame(a))
        b=interval_pick(pb,F(2*u2+1,12))
        v=interval_pick(eta,F(2*u3+1,12))
        Q=predictor(b);raw=(v+Q)%3
        out[(a,b,v,Q,Q,raw)]+=F(1,6**3)
    return dict(out)

for x in range(3):
    assert direct_step(x)==push_step(x)

D=defaultdict(F);P=defaultdict(F)
for x in range(3):
    for rec,w in direct_step(x).items():
        for rec2,w2 in direct_step(rec[-1]).items():
            D[(x,rec,rec2)]+=F(1,3)*w*w2
    for rec,w in push_step(x).items():
        for rec2,w2 in push_step(rec[-1]).items():
            P[(x,rec,rec2)]+=F(1,3)*w*w2
assert D==P and sum(P.values())==1
marg={x:sum(w for rec,w in P.items() if rec[0]==x) for x in range(3)}
assert marg=={x:F(1,3) for x in range(3)}
sea_weight=(F(1,7),F(3,5),F(7,3))
Z=sum(F(1,3)*w for w in sea_weight)
sea={rec:w*sea_weight[rec[0]]/Z for rec,w in P.items()}
assert sum(sea.values())==1
for x in range(3):
    assert sum(w for rec,w in sea.items() if rec[0]==x)==F(1,3)*sea_weight[x]/Z
# A fixed arbitrary mixed history source reading shared tags, field
# and raw output at both stages is equal under both original and
# pushforward sea, including inactive reference labels.
def Ftest(rec):
    x,r1,r2=rec
    return F((x+1)*(1+r1[0])*(2+r2[1])+r1[3]*r2[4]-r2[-1],5)
a=sum(w*Ftest(rec) for rec,w in sea.items())
b=sum(w*sea_weight[rec[0]]/Z*Ftest(rec) for rec,w in D.items())
assert a==b
print('PASS',len(P),'two-stage complete label/noise records;',
      'exact Haar marginal',marg,'one sea normalization',sum(sea.values()),
      'mixed source',a)
