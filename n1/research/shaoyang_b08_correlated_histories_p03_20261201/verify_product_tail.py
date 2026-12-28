"""Exact CPU check of the two-history crossing-chart integration.

This does not evaluate the Wilson gauge integral. The physical regular
crossing and the nonzero complete kernel are inherited analytic inputs.
Only SymPy's exact symbolic integration is used; no floating arithmetic.
"""
from pathlib import Path
import hashlib
import json
import platform
import sympy as s

x, y, a, b, k, R, r, eta, c, Z, Za = s.symbols(
    "x y a b k R r eta c Z Za", positive=True
)
passed = []


def equal(lhs, rhs):
    assert s.simplify(s.expand_log(lhs-rhs, force=True)) == 0, (lhs, rhs)


# Product crossing: four independent sign quadrants are retained.
h = k/(R*b)
actual = 4*(
    s.integrate(x*b*b/2, (x, 0, h))
    + s.integrate(k*k/(2*R*R*x), (x, h, a))
)
expected = k*k/R**2 * (1+2*s.log(a*b*R/k))
equal(actual, expected)
equal(s.limit(R**2*actual/s.log(R), R, s.oo), 2*k*k)
# The no-log replacement is false: its ratio diverges.
assert s.limit(R**2*actual, R, s.oo) == s.oo
passed.append("product_pole_exact_integral_and_log_coefficient")

# Local moment threshold: q=2-r, r>0. The normalized square [-1,1]^2
# has density |xy| and total mass one.
moment = 4*s.integrate(x**(r-1), (x, 0, 1))**2
equal(moment, 4/r**2)
equal(moment.subs(r, 1), 4)
# At q=2, a rectangular exclusion |x|,|y|>eta has log^2 divergence.
edge_cut = 4*s.integrate(1/x, (x, eta, 1))**2
equal(edge_cut, 4*s.log(eta)**2)
assert s.limit(edge_cut, eta, 0, dir="+") == s.oo
# Truncating |Y| at R produces the triangular log-domain coefficient 2.
truncated = 4*s.integrate(s.log(R*x)/x, (x, 1/R, 1))
equal(truncated, 2*s.log(R)**2)
tail_unit = expected.subs({a:1,b:1,k:1})
layer_cake = 1+2*s.integrate(x*tail_unit.subs(R,x),(x,1,R))-R**2*tail_unit
equal(layer_cake, truncated)
passed.append("sharp_local_threshold_and_truncated_second_moment")

# Negative control: if K=xy, the poles cancel and Y=1.
cancelled_moment = 4*s.integrate(x,(x,0,1))*s.integrate(y,(y,0,1))
equal(cancelled_moment, 1)
# No R>1 tail, unlike the nonvanishing K=-1 determinant fixture.
fixture_K = s.det(s.Matrix([[1, 0],[0, -1]]))
equal(fixture_K, -1)
equal(abs(fixture_K),1)
# Diagonal sharing is a different law and has a different tail exponent.
diagonal_tail = 2*s.integrate(x, (x,0,R**(-s.Rational(1,2))))
equal(diagonal_tail, 1/R)
equal(s.limit(R*diagonal_tail,R,s.oo),1)
equal(s.limit(R**2*tail_unit/s.log(R),R,s.oo),2)
passed.append("pole_cancellation_and_shared_diagonal_negative_controls")

# Retain the physical sea and current normalizations.
J = s.symbols("J", real=True)
equal((Za/Z)**2 * J/Za**2, J/Z**2)
CN=(Za/(Z*c))**2
scaled=tail_unit.subs(R,R/CN)
equal(s.limit(R**2*scaled/s.log(R),R,s.oo),2*CN**2)
passed.append("physical_and_current_normalization_scaling")

source = Path(__file__).resolve().parent / "inputs/helical_crossing.md"
raw=source.read_bytes()
blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
assert blob == "ccea74bcdef7b028967bac053300a21d394986d3"
print(json.dumps({
    "status":"PASS",
    "scope":"exact chart integrals only; inherited analytic physical crossing",
    "python":platform.python_version(),
    "sympy":s.__version__,
    "groups":passed,
    "source_git_blob":blob,
    "source_sha256":hashlib.sha256(raw).hexdigest(),
    "gpu":False,
    "repository_writes":0
},indent=2))
