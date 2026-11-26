"""Exact Clifford checks for the lattice gamma-trace calibration."""
from itertools import permutations

# Dictionary of basis blades (bit masks) with Gaussian-integer coefficients.
# All coefficients in this fixture use exactly representable half integers.
def mul(a, b):
    result = {}
    for x, c in a.items():
        for y, d in b.items():
            n = sum((y & ((1 << j) - 1)).bit_count()
                    for j in range(4) if x & (1 << j))
            result[x ^ y] = result.get(x ^ y, 0) + (-1)**n * c * d
    return {k: v for k, v in result.items() if v}

def scale(a, c):
    return {k: c*v for k, v in a.items() if c*v}

def add(*args):
    result = {}
    for a in args:
        for k, v in a.items():
            result[k] = result.get(k, 0) + v
    return {k: v for k, v in result.items() if v}

G = [{1 << j: 1} for j in range(4)]
assert all(add(mul(G[j], G[k]), mul(G[k], G[j]))
           == ({0: 2} if j == k else {}) for j in range(4) for k in range(4))

def gt(rows):
    return add(*(mul(g, row) for g, row in zip(G, rows)))

for j, k in permutations(range(4), 2):
    # q is along j and the gauge polarization is along k.
    # Strip the common Fourier phase, color delta, and external legs.
    # At aq_j=pi/2 the lattice strength coefficient is i*sin(aq_j)=i.
    blade = mul(G[j], G[k])
    P = scale(blade, 1j)
    def project(a):
        return mul(P, gt(a)).get(0, 0)
    S = [scale(mul(blade, g), -1j) for g in G]
    T = [scale(G[k], 1j) if h == j else
         scale(G[j], -1j) if h == k else {} for h in range(4)]
    assert gt(S) == {}
    assert project(T) == 2
    # The Wilson symbol is scalar W plus i*sum sin(p_h)*gamma_h.
    # Test every momentum component separately, and the scalar W.
    for t in range(5):
        D = scale(G[t], 1j) if t < 4 else {0: 1}
        B1 = [scale(D, .5) if h == k else {} for h in range(4)]
        B2 = [scale(mul(mul(G[k], g), D), .5) for g in G]
        assert project(B1) == (-.5 if t == j else 0)
        assert project(B2) == (1 if t == j else 0)

# Actual allowed dimensionless p=(0,0,0,pi/2): W=1 (m=0),
# slash term = i gamma_4 and no e1 component. q=(pi/2,0,0,0).
# Hence the two EOM contributions above vanish individually.
print("12 ordered axis pairs; exact S/T, Wilson scalar, and EOM projections")
