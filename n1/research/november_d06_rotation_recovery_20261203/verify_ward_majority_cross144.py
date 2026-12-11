"""Independent primary-author finite cross-check of the independent reviewer's majority refinement."""
from fractions import Fraction as F
from math import comb
from collections import defaultdict
from pathlib import Path
from hashlib import sha1

here=Path(__file__).resolve().parent
scope=Path("n1/research/november_d06_rotation_recovery_20261203")
dirs=[here]+[a/scope for a in here.parents]+[here.parent/"r143_leads"/"replay_repo"/scope,here.parent/"r143_research"]
pins={"ward141.md":"39ee8a6a75d999ead31524edeff52e23edb398d1","ward_radial143.md":"19968dcd04c41c5cb153ebab174f652e394b979c"}
for f,pin in pins.items():
    assert any(sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==pin for p in (d/f for d in dirs) if p.is_file() for b in (p.read_bytes(),))
def evaluate(poly,x):return sum(a*x**j for j,a in poly.items())
def coeff(k):
    m=2*k;p=defaultdict(int)
    for j in range(k,m+1):
        for a in range(j+1):p[m-j+a]+=comb(m,j)*(-1)**a*comb(j,a)
    return p
def square(p):
    s=defaultdict(int)
    for i,x in p.items():
        for j,y in p.items():s[i+j]+=x*y
    return s
ns=nh=0
for k in range(1,13):
    m=2*k;p=coeff(k);s=square(p)
    assert sum(abs(a) for a in s.values())<=3**(2*m)
    # Vanishing moments in (theta*l) through order 2k-1, not just a static cancellation.
    assert all(sum(j**r*a for j,a in s.items())==0 for r in range(2*k))
    assert sum(j**(2*k)*a for j,a in s.items())!=0
    for t in (F(1,128),F(1,16),F(1,4),F(1,2),F(5,8),F(7,8),F(63,64),F(127,128)):
        fk=evaluate(p,t);bk=evaluate(p,1/t)
        assert 0<=fk<=1 and t**(2*m)*abs(bk)<=(t*(2-t))**m<=1
        assert 0<=fk<=8*(1-t) and t**(2*m)*abs(bk)<=8*(1-t)
        if t<=F(1,4):assert fk>=F(1,2)
        ns+=1
    for l in (2,4,8):
        for z in (F(1,2),F(2,3),F(7,8)):
            t=z**l;N=(4*m+2)*l+2
            c=lambda a:z**a+z**(N-a)
            def signed(d):return sum(sj*c((j+1)*l+d) for j,sj in s.items())
            f=t*evaluate(p,t)**2+z**(N-l)*evaluate(p,1/t)**2
            assert f==signed(0)
            d=l//4;vf=sum(signed(b-a)/4 for a in (0,d) for b in (0,d))
            assert f<=vf<=512*(1-z**(l//2))**2*z**(l//2)
            nh+=1
print(f"R144 independent majority PASS: 2 immutable source pins; 12 full signed coefficient/moment systems, {ns} rational nodal/reciprocal tests, {nh} finite two-arc/native-shift experiments.")
