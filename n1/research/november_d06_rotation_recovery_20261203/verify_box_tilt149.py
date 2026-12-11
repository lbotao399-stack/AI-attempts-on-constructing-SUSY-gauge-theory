"""Finite exact guards for R149 endpoint normalizations and same-polynomial split.
Analytic compact-law estimates are not simulations. Only stdlib exact rational arithmetic."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from math import comb, factorial
from sys import argv
from hashlib import sha1
root = Path(__file__).resolve().parent.parent
pins = {
    "collective134.md": "97ad7d945335f44be0571344c4142ff9559f9e96",
    "clip_entropy134.md": "910b34a068585baa255d1135b4571d86ac7204f4",
    "hodge139.md": "7951a9720f66e1c92a2437038609ba90fe35262b",
    "hodge140.md": "14ef665f9fa9043de0063f0fdf6adea6184abf99",
    "hodge141.md": "eea11f616385cf6e5717621754a39960232c3547",
    "hodge_static142.md": "8c3c379bef44cd5e3f5e801d45583a260f5b7e80",
    "hessian_curl146.md": "412644792fbfac8be6261f400ff0116c4184d62a",
    "midpoint_ref148.md": "0bc046de364d4b523957a80ba16fb23734c48352",
    "gaussian_collar148.md": "9c859dbee6f338735f2a1e39ae376b41abf2e76a",
    "actual_sobolev_r96_review.md": "2bd23678a515f096c9ea632c9e8154470646583c",
}
for name, digest in pins.items():
    if len(argv)>1:
        p=Path(argv[1])/name
    else:
        options=[root/"r148_packet"/name, root/"r134_research"/name,
            root/"r148_input/n1/research/november_d06_rotation_recovery_20261203"/name]
        p=next(p for p in options if p.is_file())
    raw=p.read_bytes()
    assert sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==digest, name
def phi(r,x): return r*(x**3/3+r*x*x/2)
for r,e in product(map(F,range(-9,10)), repeat=2):
    assert phi(r,e-r)/4 == r**4/24-r*r*e*e/8+r*e**3/12
    assert phi(r,e)/4 == r*r*e*e/8+r*e**3/12

for z in product(range(-3,4),repeat=4):
    axial=F(sum((2*x)**4 for x in z),4)
    diag=F(sum(sum(x*y for x,y in zip(z,signs))**4
               for signs in product((-1,1),repeat=4)),16)
    harmonic=sum(x**4 for x in z)-F(sum(x*x for x in z)**2,2)
    assert (axial-diag)/6==harmonic
    assert 4*(axial-diag)/24==harmonic

# Exact fixed-scale Irwin-Hall densities over [-1,1] and their derivatives.
def pospow(x,p):
    return x**p if x>0 else F(0)
def density(m,x):
    return sum((-1)**i*comb(m,i)*pospow(x+m-2*i,m-1)
               for i in range(m+1))/F(2**m*factorial(m-1))
def density_derivative(m,x):
    return sum((-1)**i*comb(m,i)*pospow(x+m-2*i,m-2)
               for i in range(m+1))/F(2**m*factorial(m-2))
def anti(m,x):
    return sum((-1)**i*comb(m,i)*pospow(x+m-2*i,m)
               for i in range(m+1))/F(2**m*factorial(m))

samples=0
for m in range(2,37):
    assert anti(m,F(-m))==0 and anti(m,F(m))==1
    assert m*density(m,F(0))**2<=1  # actual toy density bound with conservative constant
    assert 2*(density(m,F(0))-density(m,F(m)))==2*density(m,F(0))
    for l in range(1,m*9):
        x=F(2*l-1,18)
        assert density(m,x)>=0 and density(m,-x)==density(m,x)
        assert density_derivative(m,x)<=0
        # Direct derivative at interior points comes from averaging one shorter symmetric group.
        if m>=3:
            assert density_derivative(m,x)==(density(m-1,x+1)-density(m-1,x-1))/2
        samples+=1

for n in range(4,257):
    for j in range(1,n//2+1):
        m=n//j
        assert m>=2 and j*m<=n
        assert 2*m*j>=n
        # squared product-scale comparison n²/m ≤2nj (δ_b normalized 1)
        assert F(n*n,m)<=2*n*j

for eta in map(F,range(0,17)):
    eta/=37
    assert (-3-F(15,96)-eta)+2*(-F(1,2)-F(15,96)-eta)+4+F(15,32)==-3*eta
    assert (-6-F(15,48)-2*eta)-F(1,2)-F(15,96)-eta+6+F(15,16)==-F(1,32)-3*eta
    assert (-3-F(15,96)-eta)+2*(-1-F(15,96)-eta)+4+F(15,32)==-1-3*eta
    assert (-6-F(15,48)-2*eta)-1-F(15,96)-eta+6+F(15,16)==-F(17,32)-3*eta
    assert (-2+2-eta)/2==-eta/2
    assert F(15,64)-F(1,12)==F(29,192)
    assert F(-2+2,2)+F(29,192)-eta/2-F(29,192)==-eta/2
    assert 6*(F(2,3)-eta)-4==-6*eta
    assert 8*(F(1,2)-eta)-4==-8*eta
    assert 6*(-F(1,18)-eta)+F(1,3)==-6*eta

print(f"PASS {len(pins)} immutable source pins; 722 rational endpoint signs; 2401 proper-orbit normalizations; {samples} exact symmetric box-spline density and derivative guards; grouped smoothing and all powers. No continuum or stochastic-law simulation.")
