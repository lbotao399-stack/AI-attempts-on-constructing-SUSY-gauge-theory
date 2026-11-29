"""Check the unrestricted moment witnesses against the antiperiodic Wilson stencil."""
import sympy as sp

from check_flux import B, E, minus, plus, space, time


def check(side, mass):
    t = side // 3
    cosine = -sp.Rational(1, 2)
    sine = sp.sqrt(3) / 2
    weight = 1 + cosine
    a = 2 + mass - cosine
    diagonal = a*a + 1 + sine*sine
    c = diagonal / (2*a)
    shift = sp.zeros(side)
    for x in range(1, side):
        shift[x, x-1] = 1
    shift[0, -1] = -1
    rhs = sp.eye(side)[:, 0]
    j = (diagonal*sp.eye(side) - a*(shift + shift.T)).inv() * rhs
    forward = shift*j
    backward = shift.T*j
    even = [plus*(a*j[x] - backward[x]) + minus*(a*j[x] - forward[x]) for x in range(side)]
    for momentum in (sine, -sine):
        # The magnetic source varies in direction 1; the electric source varies in direction 3.
        for gamma in (space[0], space[2]):
            column = [v - sp.I*momentum*gamma*j[x] for x, v in enumerate(even)]
            for x in range(side):
                left = column[(x-1) % side] * (-1 if x == 0 else 1)
                right = column[(x+1) % side] * (-1 if x == side-1 else 1)
                out = (a*sp.eye(4)+sp.I*momentum*gamma)*column[x] - plus*left - minus*right
                assert out == (sp.eye(4) if x == 0 else sp.zeros(4))

    def readout(sink, source, x, proj):
        return -weight * sp.trace(proj * sink * even[x] * source)

    h = j[t+1]-j[t-1]
    magnetic = -4*weight*(c*c-1)*j[t]
    mixing = 2*weight*(a-c)*h
    for use_magnetic in (False, True):
        rows = []
        for proj in (sp.eye(4), time):
            chi = readout(E, E, t, proj)
            if use_magnetic:
                chi += readout(B, B, t, proj)
            tau = 0
            sup = 0
            for dx in (-1, 1):
                factor = sp.Rational(dx, 2)
                tau += factor * readout(space[2], E, t+dx, proj)
                sup += factor * readout(E*time, E, t+dx, proj)
                if use_magnetic:
                    sup += factor * readout(B*time, B, t+dx, proj)
            rows.append((chi,tau,sup))
        (c1,t1,s1),(c2,t2,s2) = rows
        numerator = s2*t1 - s1*t2
        determinant = c1*t2 - c2*t1
        assert (t1,t2) == (-magnetic,mixing)
        if use_magnetic:
            assert numerator == -2*magnetic*mixing < 0
        else:
            assert numerator == 0
            assert determinant == -8*weight**2*j[t]*h*sine**2 > 0


if __name__ == '__main__':
    for side in (9, 12, 36):
        for m in (-sp.Rational(1,2592), sp.Integer(0), sp.Rational(1,2592)):
            check(side, m)
    print('Both witness rows passed at nine period/mass pairs, with both momentum and seam signs.')
