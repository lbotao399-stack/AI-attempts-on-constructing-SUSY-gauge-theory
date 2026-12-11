"""Exact finite-cutoff algebra fixtures; not a test of the analytic SU(2) estimates."""
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from pathlib import Path
from sys import argv

roots = [Path(p) for p in argv[1:]] or [Path.cwd()]
pins = {
    "smeared_collar_bank156.md": "261f1cfb4bcf83d8bfa7fa5e0a2146a24f7284cb",
    "clip_entropy134.md": "910b34a068585baa255d1135b4571d86ac7204f4",
    "marked_angular_flux150.md": "8c78149b5bbf8e5ce6f5f93d73200871c4cb854d",
    "actual_variance_endpoint.md": "fe2de8ad9142b770af4af3c92f6054351554e8e0",
    "dense_band155.md": "cd8ef5f8d6d56e4bbf554d1a854f0a78a964e82d",
    "annular_pressure_band154.md": "5fc5e014931017c6fd802df89044d55f3f7d747c",
}
for name, want in pins.items():
    paths = [r / name for r in roots if (r / name).is_file()]
    assert paths, (name, roots)
    data = paths[0].read_bytes()
    got = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert got == want, (name, got, want)

# Exact periodic calculus as Laurent coefficients: D=z d/dz and integration=CT.
def LA(*pairs):
    return dict(pairs)
def add(*xs):
    y = {}
    for x in xs:
        for k, v in x.items():
            y[k] = y.get(k, 0) + v
    return {k:v for k,v in y.items() if v}
def scale(x, c):
    return {k:c*v for k,v in x.items() if c*v}
def mul(*xs):
    y = {0:1}
    for x in xs:
        z = {}
        for i,a in y.items():
            for j,b in x.items():
                z[i+j] = z.get(i+j,0)+a*b
        y = {k:v for k,v in z.items() if v}
    return y
def D(x):
    return {k:k*v for k,v in x.items() if k*v}
def ct(x):
    return F(x.get(0,0))

ward, essential = 0, 0
for a,b,c,g,o in product(range(1,4),range(-1,2),range(-1,2),range(-1,2),range(-1,2)):
    w = LA((0,7),(-1,a),(1,a))
    q = LA((0,g),(-1,b),(1,b),(-2,c),(2,c))
    V = LA((0,a),(-1,1),(1,1))
    f = LA((0,2),(-1,2),(1,2))
    phi = LA((0,3),(-1,o),(1,-o),(-2,c),(2,-c))
    z = ct(w)
    expect = lambda x: ct(mul(w,x))/z
    def cov(x):
        return expect(mul(x,q))-expect(x)*expect(q)
    # The exact unmarked equation under w:
    # E[f phi]=E[(f + div_w V) phi]+E[V D phi].
    logder_times_w = add(mul(D(V),w),mul(V,D(w)))
    assert expect(mul(f,phi)) == expect(mul(f,phi)) + ct(mul(logder_times_w,phi))/z + expect(mul(V,D(phi)))
    vq = expect(mul(phi,V,D(q)))
    contact_centered = ct(mul(logder_times_w,phi,q))/z - ct(mul(logder_times_w,phi))/z*expect(q)
    rhs_minus_vq = cov(mul(f,phi)) + contact_centered + cov(mul(V,D(phi)))
    assert cov(mul(f,phi)) == rhs_minus_vq + vq
    essential += (cov(mul(f,phi)) != rhs_minus_vq)
    ward += 1
assert essential

# Exact noncommuting mixed coefficient of F(H) = Tr(H^4/2 - 2 H^2)/4.
# K diagonal stands for the physical site mass and J a real rooted link direction.
def mx(a,b,c,d):
    return (F(a),F(b),F(c),F(d))
def mm(A,B):
    a,b,c,d=A; e,f,g,h=B
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)
def ma(A,B):
    return tuple(a+b for a,b in zip(A,B))
def ms(A,k):
    return tuple(k*a for a in A)
def tr(A):
    return A[0]+A[3]
zero=mx(0,0,0,0)
def matprod(As):
    accum=mx(1,0,0,1)
    for A in As:
        accum=mm(accum,A)
    return accum
def pure_coeff(H,J,K,n):
    val=F(0)
    for inds in product(range(3), repeat=n):
        if inds.count(1)==1 and inds.count(2)==1:
            val += tr(matprod([(H,J,K)[i] for i in inds]))
    return val
exact, noncommuting=0,0
for a,b,c,d,e,f,g in product(range(-1,2),repeat=7):
    H=mx(a,b,b,c); J=mx(d,e,e,f); K=mx(g,0,0,1)
    diff = ma(ma(matprod([J,H,H]), matprod([H,J,H])), matprod([H,H,J]))
    diff=ma(diff,ms(J,-2))
    frechet=tr(mm(diff,K))/2
    coefficient= pure_coeff(H,J,K,4)/8 - pure_coeff(H,J,K,2)/2
    assert frechet==coefficient
    noncommuting += (mm(H,J)!=mm(J,H))
    exact += 1
assert noncommuting

# Exact exponent checks; these do not prove the contour or shell estimates.
eta=F(1,100)
assert 4*(F(1,12)-eta)-F(1,2)+F(1,6) == -4*eta
assert 4*F(0)-F(1,2)-F(11,20) == -F(21,20)
assert -2+8*F(1,5)+4*(1+F(1,5)) == F(22,5)
assert -2+8*F(1,5)+(1-F(1,5)) == F(2,5)
print(f"PASS: {len(pins)} immutable source pins; {ward} exact marked Laurent Haar-IBP sign checks "
      f"({essential} force a nonzero mixed contact); {exact} exact Fréchet trace coefficients "
      f"({noncommuting} noncommuting pairs); exact physical scale exponents.")
