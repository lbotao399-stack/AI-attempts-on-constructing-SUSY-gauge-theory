"""Exact factorization across complete bond labels, conditional on site tags."""
from itertools import product
from collections import Counter
from fractions import Fraction as F
from two_tag_incident import zero,A,V,I,connector,pw,form,apow,pin_sources,R,J
from fixed_link_jet import jet
from two_link_mixed import raw_mixed

def groups(axis):
    a={apow(k):k for k in range(-3,4)}
    g=Counter()
    for off in product(range(-J,J+1),repeat=4):
        k=a[connector(zero,axis,off)]
        g[(k,off!=zero)]+=pw(off)
    assert sum(g.values())==1
    assert len({k for k,l in g})>=2 # selected fallback by the prior explicit cutoff
    return sorted(g.items())

def atom(kk,w):
    (k,noncentral)=kk
    a,da,_=jet(0,2,form(V),form(apow(k)))
    return (noncentral,w*a,w*da)

def solve():
    pin_sources()
    G=[groups(d) for d in (1,2)]
    X,Y=[[atom(k,w) for k,w in g] for g in G]
    z=[F(0)]*4
    n=[F(0)]*4
    for (i,a,b),(j,c,d) in product(X,Y):
        row=[a*c,b*c,a*d,b*d]
        z=[u+v for u,v in zip(z,row)]
        if i!=j:n=[u+v for u,v in zip(n,row)]
    def slopes(rows):
        p=sum(w for n,w,dw in rows if not n)
        d=sum(dw for n,w,dw in rows if not n)
        t=sum(dw for n,w,dw in rows)
        return p,d-p*t
    p,pd=slopes(X);q,qd=slopes(Y)
    assert F(0)<p<1 and F(0)<q<1
    m=raw_mixed(n,z)
    assert m==-2*pd*qd
    # Patch.FrameTag = Patch.Points × Lattice.Order, four-axis permutations.
    patch_points=(2*R+1)**4
    site=(patch_points*24)
    return {'status':'ALL_MARKED_BOND_LABELS_CONDITIONAL_SITE_TAGS',
            'groups':[[[k,i,str(v)] for (k,i),v in g] for g in G],
            'site_tags_each':site,'joint_three_site_tags':site**3,
            'full_two_bond_labels_before_zero_mass':patch_points**2,
            'positive_two_bond_labels':(2*J+1)**8,
            'compressed_group_pairs':len(X)*len(Y),
            'Z':list(map(str,z)),'N_xor':list(map(str,n)),
            'slopes':list(map(str,(pd,qd))),'mixed':str(m)}
if __name__=='__main__':
    import json
    print(json.dumps(solve(),indent=2))
