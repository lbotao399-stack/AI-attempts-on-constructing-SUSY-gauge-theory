"""Exact cyclic root/box incidence and original normalized product law arithmetic.
This is a finite arithmetic diagnostic, not a physical sample or universal proof.
"""
from itertools import product
from fractions import Fraction as F
import random


def arc(c, radius, n):
    return {(c+d) % n for d in range(-radius, radius+1)}


def boxes(n,T):
    q=n//T
    assert q>=1
    return [set(range(i*T,(i+1)*T if i+1<q else n)) for i in range(q)]


axis_count=0
enlargement_count=0
for R in (1,3,5,9):
    for q in range(1,10):
        n=q*R
        for C in range(1,5):
            for off in range(R):
                roots = set(range(off,n,R))
                for x in range(n):
                    assert len(arc(x,C*R,n)&roots)<=2*C+1
                    axis_count+=1
            for T in range(1,n+1):
                if 4*C*R+1 > T:
                    continue
                for I in boxes(n,T):
                    expanded=set().union(*(arc(x,2*C*R,n) for x in I))
                    assert len(expanded)<=3*T+1
                    enlargement_count+=1

# Exact 4D geometry including small/dense periodic alias cases.
# Different physical labels at the same anchor count as distinct tests.
rng=random.Random(20270102)
geometry_count=0
seam_count=0
for trial in range(100):
    R=rng.choice((1,3))
    n=R*rng.randrange(1,5)
    C=1
    offs=[rng.randrange(R) for _ in range(4)]
    roots=list(product(*(range(off,n,R) for off in offs)))
    all_sites=set(product(range(n),repeat=4))
    k=3
    anchors=[tuple(rng.randrange(n) for _ in range(4)) for _ in range(4)]
    # Two face labels and two noise labels, all < k.
    labels=[("face",0,anchors[0]),("face",1,anchors[1]),
            ("noise",0,anchors[2]),("noise",1,anchors[3])]
    affected=set()
    for typ,stage,p in labels:
        local={x for x in roots if all(x[a] in arc(p[a],C*R,n) for a in range(4))}
        assert len(local)<=(2*C+1)**4
        affected.update(local)
    A=set()
    for root in affected:
        sites=set(product(*(sorted(arc(root[a],C*R,n)) for a in range(4))))
        assert len(sites) <= (2*C+1)**4*R**4
        A.update(sites)
    assert A<=all_sites
    I=set(product(*(sorted(arc(rng.randrange(n),rng.randrange(2),n)) for _ in range(4))))
    assert len(A&I)<=2*k*(2*C+1)**8*R**4
    geometry_count+=1
    seam_count+=sum(any(x[a]+C*R>=n or x[a]-C*R<0 for a in range(4)) for x in affected)

# Example of truly history-dependent and correlated predictor choices.
# Each pair of stage noise tests is a product conditional on the actual
# shared predictor, with rational rates bounded by q. No marginal
# independence or new postselection law is used.
q=F(2,5)
joint=F(0)
marginals=[F(0),F(0)]
for fine in (0,1):
    p_fine=F(1,3) if fine else F(2,3)
    for pred0 in (0,1):
        p0=(F(1,4)+F(fine,2)) if pred0 else (F(3,4)-F(fine,2))
        a=F(1+fine+pred0,10)
        b=F(1+2*pred0,10)
        for fail0,aux in product((0,1),repeat=2):
            pdraw=(a if fail0 else 1-a)*(b if aux else 1-b)
            for pred1 in (0,1):
                p1=(F(1,5)+F(fail0+aux,5)) if pred1 else (F(4,5)-F(fail0+aux,5))
                c=F(1+fine+pred1+aux,10)
                assert max(a,b,c)<=q
                for fail1 in (0,1):
                    prob=p_fine*p0*pdraw*p1*(c if fail1 else 1-c)
                    joint+=prob*fail0*fail1
                    marginals[0]+=prob*fail0
                    marginals[1]+=prob*fail1
assert joint<=q*q
assert joint != marginals[0]*marginals[1]
print("PASS",axis_count,"cyclic axis root counts;",enlargement_count,
      "box enlargements;",geometry_count,"4D site-union checks;",seam_count,
      "seam-incident roots")
print("dependent exact joint",joint,"<= uniform product",q*q,
      "and not independent product",marginals[0]*marginals[1])
