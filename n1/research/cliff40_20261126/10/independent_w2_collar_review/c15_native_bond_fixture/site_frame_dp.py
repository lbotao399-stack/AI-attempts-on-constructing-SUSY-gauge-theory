"""Exact axial-frame signature distribution on the fixed single-link fiber."""
from collections import Counter
from itertools import product, permutations
from fractions import Fraction as F
from math import factorial
from two_tag_incident import R,J,zero,pw,pin_sources,apow
AX=(0,2,3) # transverse to the changed fine edge
A1=1
S=2*R+1

def exponent(before,side,after_match,changed,target):
    if not after_match or any(target[i]!=changed[i] for i in before):return 0
    right=target[A1]>=changed[A1]+1
    return int(right)-side

def axial_signature(before,side,after_match,changed,target):
    return exponent(before,side,after_match,changed,target)-exponent(before,side,after_match,changed,zero)

def dp(changed):
    """Counts (axes preceding axis1, root side, unused-axis coordinate match)."""
    if not (-R<=changed[1]<R and all(-R<=changed[i]<=R for i in AX)):
        return {((),0,False):24*S**4}
    out={}
    for bits in product((False,True),repeat=3):
        bef=tuple(a for a,v in zip(AX,bits) if v)
        aft=len(AX)-len(bef)
        count_order=factorial(len(bef))*factorial(aft)
        sides=(changed[1]+R+1,R-changed[1])
        for side,n1 in enumerate(sides):
            base=S**len(bef)*count_order*n1
            for match,mult in [(True,1),(False,S**aft-1)]:
                if base*mult:out[(bef,side,match)]=base*mult
    assert sum(out.values())==24*S**4
    return out

def signatures(changed):
    """Merge the DP classes whose full supported offset signature is equal."""
    targets=list(product(range(-J,J+1),repeat=4))
    out=Counter()
    for (bef,side,match),weight in dp(changed).items():
        out[bytes(1+axial_signature(bef,side,match,changed,t) for t in targets)]+=weight
    return out

def outside_mean_score(before_origin):
    """Axis-3 unmarked outgoing link, terminal I, frozen site tags root=center."""
    changed0=zero
    changed3=(0,0,0,-3)
    before3=(0,) # endpoint uses order (0,1,2,3)
    total=F(0)
    values=set()
    for t in product(range(-J,J+1),repeat=4):
        a=axial_signature(before_origin,0,all(changed0[i]==0 for i in set(AX)-set(before_origin)),changed0,t)
        b=axial_signature(before3,0,all(changed3[i]==0 for i in set(AX)-set(before3)),changed3,t)
        # Axis-3 straight connector never hits the axis-1 defect.
        k=a-b
        values.add(k)
        total+=2*pw(t)*apow(k)[0] # beta_rep=0, penalty 2, E_Haar tau=0
    assert len(values)>1 # the explicit previous cutoff forces fallback
    return total

def solve():
    pin_sources()
    changed=(zero,(0,-3,0,0),(0,0,-3,0))
    ds=[signatures(c) for c in changed]
    a,b=outside_mean_score((0,)),outside_mean_score((0,3))
    assert a!=b
    return {'states':[len(d) for d in ds],'raw_mass':[sum(d.values()) for d in ds],
            'compressed_triples':len(ds[0])*len(ds[1])*len(ds[2]),
            'outside_axis3_scores':[str(a),str(b)],'outside_difference':str(a-b),
            'status':'EXACT_SITE_SIGNATURES_NOT_FULL_FIXED_V_TENSOR_CONTRACTION'}

if __name__=='__main__':
    import json
    print(json.dumps(solve(),indent=2))
