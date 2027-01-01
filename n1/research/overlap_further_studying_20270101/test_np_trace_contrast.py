"""Independent sign, constant-removal, projection and scalar checks."""
from fractions import Fraction as Q
from math import log
from random import Random

rng = Random(119)


def integral(lo, hi, power):
    # Derivative of log H for H=exp(sum c_j t^j)/t^2 is
    # integrated exactly by the endpoints even for unbounded constants.
    return hi**power-lo**power


for k in range(1, 61):
    T = 2**k
    jumps = [integral(T, 2*T, j)-integral(2*T, 3*T, j) for j in range(4)]
    assert jumps[0] == jumps[1] == 0 and jumps[2] == -2*T*T
    H = lambda x: Q(1, x*x)
    assert H(T)*H(3*T)/H(2*T)**2 == Q(16, 9)
    assert abs(log(16/9)-2*(log(2)-log(1.5))) < 1.e-15


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


# Row range on the equation line can be very small, but its product with
# the depth-dependent coefficient must still be kept before taking a limit.
for k in range(1, 121):
    slope = Q(rng.randint(-33, 31), 17)
    theta = (1, slope)
    y = (0, 1)
    b = Q(2**k)
    a = Q(137, 17) + Q(1, k)
    row = (1-slope/b**3, 1/b**3)
    P = [a*x+b*z for x, z in zip(theta, y)]
    assert dot(row, theta) == 1 and dot(row, y) == b**(-3)
    assert dot(row, P)-a == b**(-2)
    # Eliminate any constant at the same regulator before taking a quotient.
    G = [Q(rng.randint(1, 39), 97) for _ in range(2)]
    H = [g*(b**7+dot(row, P)*t) for g, t in zip(G, (5, 4))]
    assert H[0]/G[0]-H[1]/G[1] == dot(row, P)

# Sign of the connected plaquette variation with both external
# coefficients held fixed. Check it by polynomial differentiation in
# exp(-beta) before normalization.
for _ in range(80):
    x = Q(rng.randint(1, 7), 10)
    w = [rng.randint(1, 19) for i in range(7)]
    pair = [rng.randint(1, 19) for i in range(7)]
    za = [v*x**i for i, v in enumerate(w)]
    z = sum(za)
    Z = dot(za, pair)
    dz = -dot(za, range(7))
    dZ = -dot([v*i for i, v in enumerate(za)], pair)
    connected = sum(v*i*(m-Z/z) for i, (v, m) in enumerate(zip(za, pair)))/z
    assert (dZ/Z-dz/z) == -connected/(Z/z)

# In the linear transfer, scalar differences use the canceled source as
# a whole even if its raw coordinates individually grow.
for n in range(2, 36):
    w = [Q(1, 3**(j*j+1)) for j in range(n)]
    xs = [Q(1, 3**(n-s)) for s in range(n)]
    # per-step factor 2, per-root multiplicity 3 for this toy model
    errors = [Q(0)]*(n+1)
    for j in reversed(range(n)):
        errors[j] = 2*errors[j+1] + w[j]*xs[j]
    exact = sum(3**j*errors[j] for j in range(n))
    switched = sum(w[t]*xs[t]*sum(3**s*2**(t-s) for s in range(t+1)) for t in range(n))
    assert exact == switched
    assert exact <= 3*sum(3**j*wi*xi for j, (wi, xi) in enumerate(zip(w, xs)))
print("Trace contrast: 60 intervals, 120 projections, 80 signed responses and 34 scalar sums")
