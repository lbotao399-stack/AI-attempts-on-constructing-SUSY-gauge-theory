"""Exact finite controls only; no lattice Haar integration or uniform bound."""
from fractions import Fraction as F
import json
import platform


def add(a, b):
    c = dict(a)
    for k, v in b.items():
        c[k] = c.get(k, F(0)) + v
    return {k: v for k, v in c.items() if v}


def scale(a, c):
    return {k: c*v for k, v in a.items() if c*v}


def mul(a, b, exterior=True):
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            if i & j:
                continue
            sign = 1
            if exterior:
                swaps = sum((j & ((1 << n)-1)).bit_count()
                            for n in range(i.bit_length()) if i & (1 << n))
                sign = (-1)**swaps
            c[i | j] = c.get(i | j, F(0)) + sign*x*y
    return {k: v for k, v in c.items() if v}


def exp(a, n=8, exterior=True):
    result = term = {0: F(1)}
    for k in range(1, n+1):
        term = scale(mul(term, a, exterior), F(1, k))
        result = add(result, term)
    return result


def pair(i, j, c):
    return mul({1 << i: F(c)}, {1 << j: F(1)})


def integrate(a, i, j):
    # Integrate consecutive canonical pair using d_C: Pf(C)=1,
    # raw exp(-d theta0 theta1) top coefficient -d; normalized orientation -.
    mask = (1 << i) | (1 << j)
    return {k ^ mask: -v for k, v in a.items() if k & mask == mask}


def kernel(out, inp, L, root):
    assert root*root == L
    q = add(pair(out, out+1, -L), pair(inp, inp+1, -1))
    q = add(q, pair(out, inp+1, root))
    q = add(q, pair(inp, out+1, root))
    return scale(exp(q), F(1, L))


checks = 0
# Independent exterior coefficient extraction: sources 0,1; final 2,3;
# intermediate 4,5; fine 6,7. Source ordering is fixed throughout.
for L, root in [(9, 3), (25, 5)]:
    for m in [F(0), F(1, 1000000), F(1, 216), F(1, 7)]:
        psi = exp(add(pair(6, 7, -m), add(pair(0, 6, 1), pair(1, 7, 1))))
        b1, b2 = kernel(4, 6, L, root), kernel(2, 4, L, root)
        first = integrate(mul(b1, psi), 6, 7)
        sequential = integrate(mul(b2, first), 4, 5)
        direct = integrate(integrate(mul(mul(b2, b1), psi), 6, 7), 4, 5)
        assert sequential == direct  # all retained, fine-source and mixed contacts
        h = sequential[0]
        d2 = -sequential.get(12, 0)/h
        assert h == (1+(L+1)*m)/(L*L)
        assert d2 == L*L*m/(1+(L+1)*m)
        reset = integrate(mul(kernel(2, 6, L*L, L), psi), 6, 7)
        reset_d = -reset.get(12, 0)/reset[0]
        assert reset_d == L*L*m/(1+m)
        assert (reset_d == d2) == (m == 0)
        # Source-only coefficients also differ even at m=0 (kernel contacts).
        assert sequential.get(3, 0)/h != reset.get(3, 0)/reset[0]
        scalar_only = integrate(scale(b2, first[0]), 4, 5)
        assert scalar_only.get(12, 0) == 0
        if m:
            assert d2 != 0
        checks += 1

# Scalar base disintegration with the same full exterior marks: finite control,
# explicitly not a physical Haar quadrature.
r0 = [F(2), F(3), F(5)]
k1 = [[F(1, 4), F(3, 4)], [F(2, 3), F(1, 3)], [F(3, 5), F(2, 5)]]
k2 = [F(2, 7), F(5, 7)]
marks = [{0:F(i+1), 3:F(2-i), 12:F(i-1), 15:F(i*i+1)} for i in range(3)]
r1 = [sum(r0[u]*k1[u][v] for u in range(3)) for v in range(2)]
r2 = sum(k2[v]*r1[v] for v in range(2))
h1 = []
for v in range(2):
    a = {}
    for u in range(3):
        a = add(a, scale(marks[u], r0[u]*k1[u][v]/r1[v]))
    h1.append(a)
tower, joint, dropped = {}, {}, {}
for v in range(2):
    tower = add(tower, scale(h1[v], k2[v]*r1[v]/r2))
    dropped = add(dropped, scale(h1[v], k2[v]*r1[v]/r2/h1[v][0]))
    for u in range(3):
        joint = add(joint, scale(marks[u], k2[v]*k1[u][v]*r0[u]/r2))
assert tower == joint
assert scale(tower, 1/tower[0]) != scale(dropped, 1/dropped[0])

# Arbitrary finite ordered-jet quotient coefficients, including every contact.
jet_checks = 0
for r in range(1, 7):
    D = {i:F((i*7)%11+1, i+1) for i in range(1 << r)}
    expected = {i:F((-1)**i*(i+2), i+3) for i in range(1 << r)}
    N = mul(D, expected, False)
    R = {}
    for I in sorted(range(1 << r), key=int.bit_count):
        total = F(0)
        J = I
        while J:
            total += D[J]*R[I ^ J]
            J = (J-1) & I
        R[I] = (N.get(I, 0)-total)/D[0]
    assert R == expected
    assert scale(N, 1/D[0]) != expected  # missing denominator jets fails
    jet_checks += len(R)

# SU(2) quaternion real-part contact: A1=i, A2=j, Q=3/5+4k/5.
def qm(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,
            w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
A1,A2,Q=(0,1,0,0),(0,0,1,0),(F(3,5),0,0,F(4,5))
ordered=qm(qm(A2,A1),Q)[0]
reversed_contact=qm(qm(A1,A2),Q)[0]
assert ordered == F(4,5) and reversed_contact == -ordered
L,m=3,F(1,216)
d1=L*m/(1+m); d2=L*d1/(1+d1); dd=L*L*m/(1+m)
assert (d1,d2,dd,dd-d2)==(F(3,217),F(9,220),F(9,217),F(27,47740))
small_m=F(1,58320)
assert small_m <= F(2,9**3*(9**2-1))
assert 9*small_m/(1+small_m) != 9*small_m/(1+4*small_m)
print(json.dumps({
    'status':'PASS', 'python':platform.python_version(),
    'physical_flat_periodic_mode':{'L':L,'m':str(m),'d1':str(d1),
        'd2':str(d2),'reset_d':str(dd),'difference':str(dd-d2)},
    'exact_exterior_full_source_cases':checks,'quotient_coefficients':jet_checks,
    'finite_disintegration':'all four even coefficients agree',
    'ordered_SU2_contact':str(ordered),'reversed_contact':str(reversed_contact),
    'negative_controls':['reset kernel','discard intermediate source polynomial',
       'discard intermediate scalar weight','omit denominator jets','reverse SU2 order'],
    'scope':'finite exact algebra; no Haar numerical integral, thermal or uniform theorem'
},indent=2))
