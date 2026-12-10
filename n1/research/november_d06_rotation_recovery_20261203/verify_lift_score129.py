"""Exact finite support for the R129 held-lift form inverse and profile trace.
Fixtures retain nonnormal matrices; no empirical gap is assumed to imply the actual lift.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from itertools import combinations
import sympy as s

HERE=Path(__file__).resolve().parent
PINS={
 "actual_scalar_source_entropy.md":"ef917c7b875f30f4472b435d31505faea48424c1",
 "critical_mass_subpole_signed_chessboard.md":"f2f17d338387bba7ef075c905fcffe116fae9151",
 "actual_sobolev_band.md":"5080c733f72bee26304f6e6da128f2bc74f3f0b2",
 "actual_sobolev_r96_review.md":"2bd23678a515f096c9ea632c9e8154470646583c",
 "actual_rooted_green_comparison.md":"55194eedbca562472f73a3b4018121023c26d23e",
 "mass_selected_variance.md":"6e375e82bda22bd6461ccc709a09c4aae4006424",
}
def blob(b):return sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
for name,pin in PINS.items():
    attempts=[HERE/name,HERE.parent/"r129_leads"/"pins"/name,HERE.parent/"r128_leads"/"flat_replay"/name]
    if name=="critical_mass_subpole_signed_chessboard.md":
        attempts.extend(root/"n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/strict_subpole_mass_derivatives/input"/name for root in HERE.parents)
    assert any(p.is_file() and blob(p.read_bytes())==pin for p in attempts),name

def psd(a):
    for k in range(1,a.rows+1):
        for t in combinations(range(a.rows),k):
            assert a.extract(t,t).det()>=0
def hs2(a):return s.trace(a.T*a)
fixtures=0
for beta in (4,9,16,25,36):
    for off in (s.Rational(1,3),s.Rational(2,3),s.Rational(3,4)):
        Ar=s.diag(1/s.sqrt(beta),s.Rational(2,3),s.Rational(4,3))
        A=Ar*Ar
        B0=s.eye(3)+s.Matrix([[0,off,-off],[ -off,0,off/2],[off,-off/2,0]])
        assert B0+B0.T==2*s.eye(3)
        Dp=Ar*B0*Ar;delta=s.Rational(1,2*beta)
        D=Dp-delta*s.eye(3)
        Gp=Dp.inv();G=D.inv()
        C=Ar*Gp*Ar
        assert C==B0.inv()
        psd(s.eye(3)-C.T*C)
        assert G==Gp+delta*Gp**2+delta**2*Gp*G*Gp
        BG=Ar*G*Ar
        assert BG!=BG.T
        for k in range(1,5):
            h=s.Matrix([[k,-off,s.Rational(1,k)],[-off,2-k,off],[s.Rational(1,k),off,s.Rational(k,3)]])
            S=Ar.inv()*h*Ar.inv()
            assert S==S.T
            val=s.trace(G*h*G*h)
            assert val==s.trace(BG*S*BG*S)
            assert abs(val)<=hs2(BG*S)<=hs2(BG)*hs2(S)
            assert hs2(S)==s.trace(A.inv()*h*A.inv()*h)<=s.trace(A.inv()**2*h*h)
            fixtures+=1

# Shell-count surrogate to the exact cosine lower bound, with rational denominators.
shells=0
for N in (8,16,32,64):
    for beta in (4,16,64,256):
        total=F(beta*beta,N**4)
        inner=F(0);outer=F(0)
        for l in range(1,N//2+1):
            # max-radius lattice shell over-counts quotient torus boundaries.
            c=(2*l+1)**4-(2*l-1)**4
            assert c<=80*l**3
            term=F(c,N**4)/(F(1,beta)+F(l*l,N*N))**2
            total+=term
            if l*l*beta<=N*N:inner+=term
            else:
                assert term<=F(80,l)
                outer+=term
        assert inner<=240  # uniform inner ball
        assert total<=F(beta*beta,N**4)+240+80*(2+beta.bit_length())
        shells+=1

# Shifted pressure Taylor/Fubini: convex sample p with actual translated interval bounds.
m,u=s.symbols('m u')
p=m**4/4+m**2/2
P2=s.diff(p,m,2)
lo=s.Rational(-2,7);hi=s.Rational(-1,7)
a=lo-s.Rational(1,28);b=hi+s.Rational(1,28)
pressure=0
for n in range(-7,8):
    t=s.Rational(n,196)
    direct=s.integrate(p.subs(m,m+t)-p-t*s.diff(p,m),(m,lo,hi))/(hi-lo)
    integral=t*t*s.integrate(s.integrate((1-u)*P2.subs(m,m+u*t),(m,lo,hi)),(u,0,1))/(hi-lo)
    assert direct==integral>=0
    cap=t*t*s.integrate(P2,(m,a,b))/(2*(hi-lo))
    assert integral<=cap
    pressure+=1
print(f"PASS {len(PINS)} pins, {fixtures} exact nonnormal lift resolvent/sandwich and weighted trace fixtures, {shells} exact four-dimensional shell-price checks, {pressure} shifted-pressure Fubini identities.")
