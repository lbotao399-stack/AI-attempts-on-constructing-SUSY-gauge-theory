#!/usr/bin/env python3
"""Finite checks for genuine dense localization telescope and source/physical prices."""
from fractions import Fraction as Q
from itertools import product
from hashlib import sha1
from pathlib import Path
import sys

def blob(p):
    x=p.read_bytes()
    return sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
roots=[Path(arg) for arg in sys.argv[1:]]
pins={
    "mask_gap154.md":"199289fca28db4431575d9f1cfdf02c29449ab5c",
    "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
    "transported_heat_ward158.md":"3999db9b06897ba1766b2f9f4e16ce38a6bc39f0",
    "selector_ward159.md":"85100fe317ab4ef948bba5b2b429d0692c968a26",
    "affine_e14_score159.md":"462b4711270059d7808c88b347427b1d3e8f439e",
    "scalar_heat_jets159.md":"b9bbf28ee297c959e37452e71c1ce3c56720d662",
    "guarded_moving_price160.md":"b75cf3f58ad4ddc11fd50c39a8483674a8b93be6",
}
for n,b in pins.items():
    assert any((d/n).is_file() and blob(d/n)==b for d in roots),n

n=7
states=list(product((-1,1),repeat=n))
dense=[{0,2,4,6},{1,3,5}]
all_indices=set(range(n))
telescope=far=strong=0
for a,b in product(range(2,5),repeat=2):
    # Nonproduct law, coupling within each dense class via distance-2 terms.
    wt=[a**sum(s[i]==s[i+1] for i in range(n-1))*b**sum(s[i]==s[i+2] for i in range(n-2))
        for s in states]
    z=sum(wt)
    def vadd(xs,ys,c=1):
        return [x+c*y for x,y in zip(xs,ys)]
    def scale(xs,c):
        return [c*x for x in xs]
    def l1(xs):
        return sum(Q(w,z)*abs(x) for x,w in zip(xs,wt))
    def ip(xs,ys):
        return sum(Q(w,z)*x*y for x,y,w in zip(xs,ys,wt))
    def cond(xs,active):
        idx=sorted(all_indices-active)
        d,den={},{}
        for s,x,w in zip(states,xs,wt):
            key=tuple(s[i] for i in idx)
            d[key]=d.get(key,0)+w*x
            den[key]=den.get(key,0)+w
        return [Q(d[k],den[k]) for s in states if (k:=tuple(s[i] for i in idx)) in d]
    def update(xs,allowed):
        return scale(vadd(cond(xs,dense[0]&allowed),cond(xs,dense[1]&allowed)),Q(1,2))
    def exact_update(xs):
        return update(xs,all_indices)
    f=[Q(2*s[0]+s[1],3) for s in states]
    g=[Q(s[5]+2*s[6],3) for s in states]
    truth=trial=f
    err=0
    for r in range(2,5):
        B=set(range(r))
        new_trial=update(trial,B)
        new_truth=exact_update(truth)
        err+=l1(vadd(exact_update(trial),new_trial,-1))
        assert l1(vadd(new_truth,new_trial,-1))<=err
        assert ip(g,new_trial)==ip(g,f)
        assert l1(vadd(exact_update(truth),exact_update(trial),-1))<=l1(vadd(truth,trial,-1))
        telescope+=1
        far+=1
        if ip(g,new_truth)!=ip(g,f): strong+=1
        trial,truth=new_trial,new_truth
assert strong, "Whole dense mask need not have exact far locality."

epsilon=Q(547,32)
for tau,ell in [(Q(1,5),Q(21,40)),(Q(1,2),Q(21,40)),(Q(53,100),Q(531,1000))]:
    assert ell>tau
    assert epsilon-10-tau/2>6
    assert 6-4-Q(6,5)==Q(4,5)
    assert Q(12,5)-4*ell-tau/2>0
    assert Q(8,5)-2*ell-tau/2>0
    assert epsilon-12-3*tau/2>0
print(f"PASS {len(pins)} immutable pins; {telescope} exact L1 telescopes, {far} restricted far-pair equalities, "
      f"{strong} nonzero actual dense far controls, three genuine short-time exponent budgets.")
