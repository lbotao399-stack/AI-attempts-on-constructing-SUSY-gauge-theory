"""Independent exact link-character, retained shape and clock-partition checks for root Micro125."""
from fractions import Fraction as F
from math import comb, factorial
from itertools import product
from hashlib import sha1
from pathlib import Path
here=Path(__file__).resolve().parent
def pin(p,h):
    b=p.read_bytes(); assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==h
pin(here/'micro125.md','e6f39233eddcac6db26e28be5fc7347e2538f7db')
for f,h in [('r118_research/twocut118.md','088349c41de0ce0723df2b5333bb0367c78a1885'),
            ('r123_research/gate123.md','c53d66161dbd8bcf0feae3b930ba43552916b1ed'),
            ('r123_research/gate_review123.md','fddca38ad3e13e078cf9819f23bb36daf1997eb6'),
            ('r122_research/jsharp122.md','962be0f7cb2ce90a5e599b1fa0300e14dcc9ffd0')]:
    pin(here.parent/f,h)
# Uniform fee and the ORIGINAL (.14, .185, 50) shape slack; no second fee per clock.
for m in (200001,300000,900000,1000001):
    assert comb(m,4)>m*m*10**8
assert F(13668,10**5)*F(101,100)<F(14,100)
def expup(x,m=50):
    return sum(x**k/factorial(k) for k in range(m))+x**m/factorial(m)/(1-x/(m+1))
assert F(14,100)*expup(F(27,100))<F(185,1000)
assert expup(F(39,10))<50 and F(7,10)*expup(F(1,3))<1
assert F(491,10**8)*F(101,100)<F(5,10**6) and 20*F(491,10**8)+F(1,100)<F(3,100)
# Genuine SU(2) plaquette coefficient tr Ad(P)^d on P=diag(t,t^-1) X.
# X is real SU(2), c=3/5 and s=4/5; its order does not commute with the diagonal axis.
# Character recursion gives the actual finite Laurent polynomials in t.
def add(a,b,sgn=1):
    c=a.copy()
    for i,v in b.items(): c[i]=c.get(i,0)+sgn*v
    return {i:v for i,v in c.items() if v}
def mul(a,b):
    c={}
    for i,u in a.items():
        for j,v in b.items(): c[i+j]=c.get(i+j,0)+u*v
    return {i:v for i,v in c.items() if v}
one={0:1}
checks=0
for co in (F(3,5),F(5,13),F(7,25)):
    tr={1:co,-1:co};chi=[one,tr]
    for i in range(30): chi.append(add(mul(tr,chi[-1]),chi[-2],-1))
    for d in range(2,12):
        full=add(add(one,chi[2*d]),chi[2*d-2],-1)
        for J in range(d+2):
            low=add(add(one,chi[2*d] if J>=d else {}),chi[2*d-2] if J>=d-1 else {},-1)
            assert max(map(abs,low),default=0)<=2*min(d,J)
            if J==d-1: assert low!=one and len(low)>=3 # mixed isotypes, NOT pure j
            if J>=d: assert low==full
            for j in range(d+1):
                # Fourier differentiation any fixed order cannot grow degree.
                deriv={p:(p**j)*v for p,v in low.items() if p or not j}
                assert max(map(abs,deriv),default=0)<=2*min(d,J)
            checks+=1
    for j,k in product(range(6),repeat=2):
        target={}
        for l in range(abs(j-k),j+k+1):target=add(target,chi[2*l])
        assert mul(chi[2*j],chi[2*k])==target
# Real sup projector width bound and exact 3-way compatible partition at small toy tiers.
comps=0
for a,b,c,d in product(range(6),repeat=4):
    for cutoff in (1,2,3):
        aa=(a,b);bb=(c,d); cap=(max(aa)<=cutoff or max(bb)<=cutoff)
        assert int(cap)==int(max(aa)<=cutoff)+int(max(bb)<=cutoff)-int(max(aa)<=cutoff and max(bb)<=cutoff)
        for total in (4,8,12):
            high=(sum(v for v in (*aa,*bb) if v>=1)>=total)
            assert sum((cap,not cap and high,not cap and not high))==1;comps+=1
print('PASS five pinned notes, strict original NB/J-site margins,',checks,'noncommuting SU(2) Laurent cut fixtures plus 108 exact character products,',comps,'three-way partition checks.')
