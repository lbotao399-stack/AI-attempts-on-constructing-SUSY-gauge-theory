"""R144: exact two-arc and polynomial identities, plus actual-source Git blob guards.
Run python3 -I -B verify_ward_bandpass144.py. No numerical extrapolation."""
from pathlib import Path
from fractions import Fraction as F
from math import comb
from collections import defaultdict
from hashlib import sha1

base=Path(__file__).resolve().parent
scope=Path("n1/research/november_d06_rotation_recovery_20261203")
pins={"ward141.md":"39ee8a6a75d999ead31524edeff52e23edb398d1",
      "ward_slow142.md":"101030f9bf6adcc7dce9a929df64f8cbfd9ba11a",
      "ward_locality_split142.md":"f50d2d14176a51ef8f130b0529c3809096e87ad4",
      "ward_radial143.md":"19968dcd04c41c5cb153ebab174f652e394b979c",
      "ward_radial_referee143.md":"75ba50f0e20a22a651872d483afbcfd98ff1ec3c",
      "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4"}
dirs=[base]+[a/scope for a in base.parents]+[base.parent/("r%d_leads"%j)/"replay_repo"/scope for j in (144,143,142)]
for name,pin in pins.items():
    assert any(sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==pin for p in (d/name for d in dirs) if p.is_file() for b in (p.read_bytes(),)), name

def C(N,q,t): return q**t + q**(N-t)
def ker(N,q,l,k):return (1-q**l)**(2*k)*(q**l+q**(N-(2*k+1)*l))
def read(N,q,l,k,d=0):
    return sum((-1)**j*comb(2*k,j)*C(N,q,(j+1)*l+d) for j in range(2*k+1))
n=0
for N in (96,160,224):
    for l in (2,4,8,16,24,32):
        for k in (1,2,3,4,6):
            if (2*k+2)*l>N:continue
            for q in (F(7,8),F(2,3),F(1,2),F(1),F(1,7)):
                g=ker(N,q,l,k); assert g==read(N,q,l,k) and 0<=g<=2*ker(N,q,l,1)
                # Actual nontrivial two-end probability law, including unequal shifts and normalized weights.
                atoms=[(0,F(2,5)),(l//8,F(3,5))]
                D=sum(w*q**a for a,w in atoms)*sum(w*q**(-a) for a,w in atoms)
                v=sum(w*u*read(N,q,l,k,a-b) for a,w in atoms for b,u in atoms)
                assert v==g*D and g<=v<=8*ker(N,q,l//2,1)
                n+=1
row=0
for k in range(1,71):
    for a in [F(1,4*k), F(1,8*k), F(1,(4*k)**2)]:
        assert (1-a)**(2*k)>=F(1,2)
        assert a*(1-a)**(2*k)>=F(1,2*(4*k)**2)
        row+=1
# Equality in the entire cyclic translation algebra, including every true clock frequency at once.
ph=0
for N in (48,128):
    for x in (1,2,4,8):
        for k in (1,2,3,4,6):
            if (2*k+2)*x>N:continue
            symbol={0:1}
            for _ in range(2*k):
                nxt=defaultdict(int)
                for i,c in symbol.items():nxt[i]+=c; nxt[(i+x)%N]-=c
                symbol=nxt
            direct=defaultdict(int)
            for j in range(2*k+1):direct[((1+j)*x)%N]+=(-1)**j*comb(2*k,j)
            assert {((i+x)%N):v for i,v in symbol.items()}==dict(direct)
            assert sum(direct.values())==0 and sum(map(abs,direct.values()))==4**k
            ph+=1
# Bernoulli and clock-price guards are exact inequalities on both actual powers of N,
# using conservative upper gamma=1/128 > source exponent and N whose 128th root is integral.
pays=0
for b in (1,2,4):
    N=2**(128*b); k=128*b
    for W in (F(1,N),F(1,2**(64*b))):
        target=W**3/F(2**b)
        comb_cost=W*F(1,4)**(2*k)
        taper_cost=4**k * W**4 / N**3
        assert comb_cost<target/N**1 and taper_cost<target
        pays+=1
print(f"R144 PASS: {len(pins)} immutable actual source blobs; {n} exact cyclic two-arc/endpoint-smear kernels; {row} dyadic-height Bernoulli checks; {ph} full cyclic polynomials; {pays} finite calendar budgets.")
