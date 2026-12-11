"""Exact hidden-label overlap and failure-budget checks; no claim about Wilson prevalence."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha1
import sys
scope=Path(sys.argv[1])
for name,h in {
    "center_quotient_covariant_transport.md":"cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9",
    "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
    "replica_seam151.md":"c19ba555723f149a20d7c32ae2a0d05fbd909601",
}.items():
    b=(scope/name).read_bytes()
    assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==h
K=F(2)
small=0; exclusions=0; cases=0; sat=0
arrays=list(product((0,1,2,8),repeat=3))
for aa,bb in product(arrays,repeat=2):
    D,E=sum(aa),sum(bb)
    if not(D+E): continue
    m=sum(x for x,y in zip(aa,bb) if x>K*y)
    n=sum(y for x,y in zip(aa,bb) if y>K*x)
    q=F(m,D) if D else 1; qp=F(n,E) if E else 1
    # reference two-point orbit. The left side is (D+E)*(E M) on this orbit
    # and the right uses (D+E)*E Q = m+n.
    assert (D+E)*(q+qp) <= (3+2*K)*(m+n)
    if q<=F(1,8) and qp<=F(1,8):
        assert D and E
        small+=1
    for patt in product((-1,1),repeat=3):
        if not(D and E):continue
        l=F(sum(s*x for s,x in zip(patt,aa)),D); lp=F(sum(s*y for s,y in zip(patt,bb)),E)
        sign=1 if l>=0 else -1
        bad=[s!=sign for s in patt]
        p=F(sum(x for x,z in zip(aa,bad) if z),D)
        pp=F(sum(y for y,z in zip(bb,bad) if z),E)
        assert 2*p==1-abs(l) and 2*pp==1-sign*lp
        assert E*pp<=E*qp+K*D*p
        if q<=F(1,2):
            assert F(D,E)<=2*K
            assert 1-sign*lp<=2*qp+2*K*K*(1-abs(l))
        if max(q,qp)<=F(1,8):
            A=2*K*K
            if A*(1-abs(l))<=F(1,4):
                u=(D*l+E*lp)/(D+E)
                assert sign*lp>=F(1,2) and sign*u>=F(1,2)
                sat+=1
        if (l*lp<0) and min(abs(l),abs(lp))>F(1,2):exclusions+=1
        cases+=1
assert small>0 and sat>0 and exclusions>0
print(f"3 source pins, {len(arrays)**2-1} hidden-density two-point orbits including zeros; {cases} event comparisons, {small} two-sided clean orbits and {sat} checked saturated sign retentions, plus {exclusions} strongly opposite cases before qualification")
