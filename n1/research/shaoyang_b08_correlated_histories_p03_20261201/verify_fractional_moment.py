"""Exact layer-cake constants for actual-law fractional-moment corollary.

No finite model is used as a premise for a physical theorem. The input
analytic sublevel theorem is byte-pinned. The code checks only integration,
normalization and the finite rational exponent choices in the corollary.
"""
from pathlib import Path
import hashlib
import json
import platform
import sympy as s

q, gap, C, t = s.symbols("q gap C t", positive=True)
alpha = q+gap
t0=C**(1/alpha)
first=q*s.integrate(t**(q-1),(t,0,t0))
second=q*C*s.integrate(t**(-gap-1),(t,t0,s.oo))
# Positive C permits canonical merging of powers before squaring the integral.
second=s.simplify(s.powsimp(second,force=True))
expected=alpha/gap*C**(q/alpha)
assert s.simplify(first+second-expected)==0
assert s.simplify((first+second)**2-expected**2)==0

# Literal all-link count: N^4 sites, four positive links per site.
N=s.symbols("N",positive=True,integer=True)
r=4*N**4
a=1+s.Rational(1,4)/r
qN=1+s.Rational(1,32)/N**4
assert s.simplify(a-(1+s.Rational(1,16)/N**4))==0
assert s.simplify(a/(a-qN)-(32*N**4+2))==0
assert s.simplify(a/(a-1)-(16*N**4+1))==0
for n in (36,1296,2592):
    an=a.subs(N,n)
    qn=qN.subs(N,n)
    assert 1 < qn < an < 2
    assert an/(an-qn)==32*n**4+2

# Better one-link cap-normalized exponent, without dropping its scale.
one_a=s.Rational(5,4)
assert one_a/(one_a-1)==5
one_q=s.Rational(9,8)
assert one_a/(one_a-one_q)==10
assert one_q/one_a==s.Rational(9,10)

# No L2 assertion follows from either a=1+1/(16N^4) or a=5/4.
assert one_a < 2
assert s.simplify((2-a).subs(N,1))>0

# Actual physical determinant normalization: two independent copies.
Za,Z,c,Fk,Fp,J=s.symbols("Za Z c Fk Fp J",positive=True)
CN=(Za/(Z*c))**2
assert s.simplify(CN*J/Za**2-J/(Z**2*c**2))==0
rhs=(CN*Fk/Fp**2)**q*(alpha/gap)**2*C**(2*q/alpha)
direct=(CN*Fk)**q*(Fp**(-q)*expected)**2
assert s.simplify(rhs-direct)==0

source=Path(__file__).resolve().parent / "inputs/local_pfaffian_sublevels.md"
raw=source.read_bytes()
blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
assert blob=="ade4470c7158f9ecf343bf57322264ce9a486b93"
print(json.dumps({
    "status":"PASS",
    "scope":"layer-cake integration and constants, not physical integral evaluation",
    "python":platform.python_version(),
    "sympy":s.__version__,
    "checks":[
        "exact_layer_cake_split_and_independent_product",
        "r_equals_4N4_and_strict_finite_volume_q_range",
        "one_link_q_9_over_8_exact_constant",
        "no_L2_inference_and_normalization"
    ],
    "source_git_blob":blob,
    "source_sha256":hashlib.sha256(raw).hexdigest(),
    "gpu":False,
    "repository_writes":0
},indent=2))
