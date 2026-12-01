"""Independent finite probes of pinned QCD source conventions; not Lean or continuum."""
from itertools import product
from fractions import Fraction as F
from pathlib import Path
import argparse, hashlib, json
import sympy as sp

ap = argparse.ArgumentParser()
ap.add_argument("--source", type=Path, required=True)
args=ap.parse_args()
manifest=args.source/"comparator/submission-inputs.sha256"
input_count=0
if manifest.is_file():
    for line in manifest.read_text().splitlines():
        want,rel=line.split(maxsplit=1)
        val=hashlib.sha256((args.source/"proof"/rel).read_bytes()).hexdigest()
        assert val==want,rel
        input_count+=1
    assert input_count==7597

# Actual AP shift, including the negative edge; verify at all sites of
# the one-axis plane used in the quadratic read.
shifts=waves=0
for n in [3,4,6,8,12]:
    k=sp.pi/n
    # Independently verify phase AP continuation; one-site read of each seam.
    for j in range(n):
        forward=(-1 if j==n-1 else 1)*sp.exp(sp.I*k*((j+1)%n))
        backward=(-1 if j==0 else 1)*sp.exp(sp.I*k*((j-1)%n))
        assert sp.expand_complex(forward/sp.exp(sp.I*k*(j+1))).simplify()==1
        assert sp.expand_complex(backward/sp.exp(sp.I*k*(j-1))).simplify()==1
        shifts+=2
    for j in range(n):
        theta=2*sp.pi*j/n; nxt=2*sp.pi*((j+1)%n)/n
        f=(sp.cos(nxt)-sp.cos(theta))**2+(sp.sin(nxt)-sp.sin(theta))**2
        # Exact trigonometric symbolic reduction, no numerical rounding.
        assert sp.trigsimp(f-4*sp.sin(k)**2).simplify()==0,(n,j)
        waves+=1
# Original scalar AP shifts with explicit four-spinor trace.
I=sp.eye(2)
s1=sp.Matrix([[0,1],[1,0]])
s2=sp.Matrix([[0,-sp.I],[sp.I,0]])
s3=sp.diag(1,-1)
g=[sp.kronecker_product(s1,I)]+[sp.kronecker_product(s2,S) for S in (s1,s2,s3)]
for i,j in product(range(4),repeat=2):
    assert g[i]*g[j]+g[j]*g[i]==(2*sp.eye(4) if i==j else sp.zeros(4))
m,z=sp.symbols("m z")
for n in (4,6,8):
    k=sp.pi/n
    for dof in (1,4):
        D=(m+dof*(1-sp.cos(k)))*sp.eye(4)+sp.I*sp.sin(k)*sum(g[:dof],sp.zeros(4))
        want=m+dof*(1-sp.cos(k))
        assert sp.simplify(sp.trace(D)/4-want)==0
# Actual free finite n=6 momentum k=(pi/2,...,pi/2) with Wilson block.
D=4*sp.eye(4)+sp.I*sum(g,sp.zeros(4))
r=(-5,-3,-1,1,3,5)
Q=sp.Poly(sp.prod((D+rr*z*sp.eye(4)).det() for rr in r),z)
assert sum(r)==0 and sum(i*i for i in r)==70
assert Q.as_expr().subs(z,-z)==Q.as_expr()
assert Q.nth(1)==0 and 2*Q.nth(2)==-70*Q.nth(0)*sp.trace(D.inv()**2)
# A singular flavor block does not invalidate the exact evenness.
Ds=D- (4+2*sp.I)*sp.eye(4)
assert Ds.det()==0
R=sp.Poly(sp.prod((Ds+rr*z*sp.eye(4)).det() for rr in r),z)
assert R.nth(0)==0 and R.as_expr().subs(z,-z)==R.as_expr() and R.degree()==24
# AP time n=2 with spatial-periodic directions exactly as in the SUSY
# regulator. Both thermal momenta and all spatial corners contribute,
# four Dirac spin outputs and 3 adjoint colors; Pf is half the determinant.
fac=[]
for time_sign,*spatial in product((-1,1),(0,1),(0,1),(0,1)):
    W=1+2*sum(spatial)
    T=(m+W)*sp.eye(4)+sp.I*time_sign*g[0]
    ax=(m+W)**2+1
    assert sp.expand(T.det()-ax**2)==0
    fac.append(ax)
freq0=sum(F(3*int(Fa.diff(m).subs(m,0)),int(Fa.subs(m,0))) for Fa in fac)
assert freq0>0 and len(fac)==16
print(json.dumps({"manifest_files_rehashed":input_count,"original_AP_seam_checks":shifts,
  "exact_Wilson_wave_checks":waves,"Clifford_checks":16,"free_quadratic_reads":6,
  "regular_ray_invertible":True,"singular_ray_even":True,
  "free_adj_Majorana_log_Pf_mass_derivative":str(freq0),
  "Lean_or_continuum_rerun":False},sort_keys=True))
