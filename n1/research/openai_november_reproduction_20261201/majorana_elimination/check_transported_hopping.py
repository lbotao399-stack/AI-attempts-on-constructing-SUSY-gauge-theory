"""Exact source, orientation, Gauss-arc and thermal moment checks."""
from itertools import product
import sympy as sp


def cross(axis):
    x, y, z = axis
    return sp.Matrix([[0,-z,y], [z,0,-x], [-y,x,0]])


def spin_color():
    eye = sp.eye(4)
    pauli = (sp.Matrix([[0,1],[1,0]]), sp.Matrix([[0,-sp.I],[sp.I,0]]), sp.diag(1,-1))
    gamma = [sp.kronecker_product(pauli[0], sp.eye(2))]
    gamma.extend(sp.kronecker_product(pauli[1], g) for g in pauli)
    charge = gamma[0]*gamma[2]
    reflection = sp.I * sp.prod(gamma) * gamma[2]
    assert reflection.T*charge*reflection == charge and reflection.det() == 1
    for i, g in enumerate(gamma):
        assert reflection.inv()*g*reflection == (-g if i == 2 else g)
    proj = (eye-gamma[1])/2
    axes = (sp.Matrix([1,0,0]), sp.Matrix([0,1,0]), sp.Matrix([0,0,1]))
    rotations = (sp.eye(3), sp.Matrix([[0,-1,0],[1,0,0],[0,0,1]]),
                 sp.Matrix([[0,0,1],[1,0,0],[0,1,0]]))
    for n, r in product(axes, rotations):
        generator = -2*cross(n)
        directed = sp.kronecker_product(charge*proj, generator)
        assert directed-directed.T == -sp.kronecker_product(charge*gamma[1], generator)
        derivative = generator*r
        shifts = sp.zeros(6)
        shifts[:3,3:] = derivative
        shifts[3:,:3] = -derivative.T
        pairing = (sp.I/2)*sp.kronecker_product(sp.I*pauli[1]*pauli[0], shifts)
        assert (pairing.H*pairing).trace()/2 == 4
        for w in rotations:
            for g, h in product(rotations, repeat=2):
                before = w.T*generator*w
                transformed = g*w*h.T
                assert transformed.T*(g*generator*g.T)*transformed == h*before*h.T
    spin_trace = (gamma[1]*gamma[0]*gamma[1]*(-gamma[0])).trace()
    for n, m in product(axes, repeat=2):
        # Each long propagator has the denominator 2*pi^2. Strip pi^4.
        value = -spin_trace*((-2*cross(n))*(-2*cross(m))).trace()/8
        assert value == 4*n.dot(m)
    assert sum(4*n.dot(n)/4 for n in axes) == 3


def temporal_plaquettes():
    for n in (9,36,39):
        # Each spatial edge at time s touches the two temporal faces s-1 and s.
        for d in range(1,n):
            assert bool({0,n-1} & {d,(d-1)%n}) == (d in {1,n-1})
    # The mixed derivative of tr(exp(u L) U V^-1 exp(-v L))/2 at U=V.
    l = sp.diag(sp.I,-sp.I)
    assert -(l*l).trace()/2 == 1


def spectral_sums():
    n = 18
    transfer = sp.diag(4,4,2,3)
    physical = sp.diag(1,1,0,0)
    colored = sp.Matrix([[0,0,1,2],[0,0,-1,3],[1,-1,0,0],[2,3,0,0]])
    singlet = sp.Matrix([[1,1,2,1],[1,-2,3,1],[2,3,1,0],[1,1,0,2]])
    lambdas = transfer.diagonal()
    readings = []
    for d in range(1,n):
        c = (physical*transfer**(n-d-1)*colored*transfer**(d-1)*colored).trace()
        direct = sum(lambdas[i]**(n-d-1)*lambdas[j]**(d-1)*colored[i,j]**2
                     for i,j in product((0,1),(2,3)))
        assert direct == c > 0
        readings.append(c)
        full = (transfer**(n-d-1)*singlet*transfer**(d-1)*singlet).trace()
        folded = 0
        for i,j in product(range(4),repeat=2):
            if lambdas[i] < lambdas[j]:
                continue
            q = lambdas[j]/lambdas[i]
            multiplicity = sp.Rational(1,2) if q == 1 else 1
            weight = multiplicity*lambdas[i]**(n-2)*q*singlet[i,j]**2
            folded += weight*(q**(d-2)+q**(n-d-2))
        assert folded == full
    assert all(b*b <= a*c for a,b,c in zip(readings,readings[1:],readings[2:]))


if __name__ == "__main__":
    spin_color()
    temporal_plaquettes()
    spectral_sums()
    print("9 one-bond spin/color derivatives, 243 line-frame transformations,")
    print("81 plaquette-contact lags, 34 spectral sums and 15 log-convexities passed.")
