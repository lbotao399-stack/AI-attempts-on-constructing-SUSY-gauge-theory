"""Fixed-V candidate dependency graph and exact safe elimination of inactive frames."""
from itertools import product
from collections import Counter
from site_frame_dp import dp,R,J,AX,axial_signature
from two_tag_incident import pw,apow,pin_sources
from fractions import Fraction as F
from two_tag_incident import N,C,L
from math import prod

def local_origin(site):
    return tuple((-(L*q)+N//2)%N-N//2 for q in site)

def has_state(changed):
    # Is there any supported offset whose frame can differ from the
    # identity? Toggling the frame of the same t requires at least 2
    # signatures; the zero signature is always available on this fiber.
    for (B,side,match) in dp(changed):
        if not match or any(abs(changed[a])>J for a in B):
            continue
        if -J<=changed[1]<J:
            return True
        # All target coordinates are on the same side. A nonempty B
        # allows switching the previously traversed transverse coordinates
        # between match and mismatch. A crossing must be possible.
        if B and (int(changed[1]<-J)!=side):
            return True
    return False

def head(x,d):
    return tuple((v+(i==d))%C for i,v in enumerate(x))

def crossing(x,d):
    # Any supported straight connector from x never hits the sole
    # perturbed axis-1 bond unless d==1 and its transverse offset
    # is fixed to a supported local coordinate.
    a=local_origin(x)
    return d==1 and 0-J<=a[1]<=L-1+J and all(abs(a[i])<=J for i in AX)

def groups_at_bond(x,d,left,right):
    """Original full local bond marginal conditional on endpoint signatures."""
    a,b=local_origin(x),local_origin(head(x,d))
    out=Counter()
    for t in product(range(-J,J+1),repeat=4):
        u=axial_signature(*left,a,t)-axial_signature(*right,b,t)
        if d==1 and all(t[i]==a[i] for i in AX) and t[1]<=a[1]<t[1]+L:
            u+=1
        out[u]+=pw(t)
    assert sum(out.values())==1
    return out

def witness():
    x=(0,0,0,0); d=3
    left=[((0,),0,True),((0,3),0,True)]
    right=[((0,),0,False),((0,3),0,True)]
    assert all(l in dp(local_origin(x)) for l in left)
    assert all(r in dp(local_origin(head(x,d))) for r in right)
    vals={}
    for i,l in enumerate(left):
        for j,r in enumerate(right):
            vals[i,j]=sum(2*w*apow(u)[0] for u,w in groups_at_bond(x,d,l,r).items())
    # All unmarked-bond factors are 1 at beta=0. The derivative of
    # their 2x2 determinant is this mixed difference of first jets.
    delta=vals[0,0]+vals[1,1]-vals[0,1]-vals[1,0]
    assert delta
    return dict(score_matrix=[str(vals[i,j]) for i,j in product(range(2),repeat=2)],
                rank_one_determinant_first_jet=str(delta))

def solve():
    pin_sources()
    sites=list(product(range(C),repeat=4))
    active={x for x in sites if has_state(local_origin(x))}
    edges=[(x,d,head(x,d)) for x in sites for d in range(4)]
    n=Counter()
    lanes=Counter()
    line8=[(0,i,0,0) for i in range(C) if (0,i,0,0) in active]
    for x,d,y in edges:
        k=(x in active)+(y in active)
        if k==0 and not crossing(x,d):
            n['constant_identity']+=1
        elif k==0:
            n['no_site_dep_nonidentity_connector']+=1
        elif k==1:
            n['one_active_candidate']+=1
        else:
            n['two_active_candidates']+=1
            lanes[d]+=1
    footprint=Counter()
    for t in active:footprint[t[1]]+=1
    return {'active':len(active),'inactive':len(sites)-len(active),'bonds':dict(n),
            'axis_two_active_candidate':dict(lanes),'per_axis1_slice':dict(sorted(footprint.items())),
            'axis1_line_at_transverse_origin':line8,
            'outside_actual_two_site_factor':witness(),
            'scope':'pair-factor candidate graph; 2 active endpoints do not prove 2-site dependence'}
if __name__=='__main__':
    import json
    print(json.dumps(solve(),indent=2))
