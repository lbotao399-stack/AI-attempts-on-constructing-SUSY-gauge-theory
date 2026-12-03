"""Exact projection of the true AP temporal Wilson symbol onto an x3 recurrence."""

import sympy as s


def cs(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def rx(c, z):
    return s.Matrix([[1, 0, 0], [0, c, -z], [0, z, c]])


def ry(c, z):
    return s.Matrix([[c, 0, z], [0, 1, 0], [-z, 0, c]])


def rz(c, z):
    return s.Matrix([[c, -z, 0], [z, c, 0], [0, 0, 1]])


def check_slab():
    i = s.I
    Id = s.eye(4)
    zero = s.zeros(2)
    paulis = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -i], [i, 0]]), s.diag(1, -1)]
    def spatial_gamma(sigma):
        return zero.row_join(sigma).col_join(sigma.row_join(zero))
    g = [s.diag(1, 1, -1, -1)] + [spatial_gamma(p) for p in paulis]
    cphi, sphi = -s.sqrt(2)/2, s.sqrt(2)/2
    time_frequency = cphi - i*sphi  # p_t = -3π/4, N_t=36 has the original AP sign
    assert s.expand_complex(time_frequency**36).simplify() == -1
    v = s.Matrix([1, -i, 0])/s.sqrt(2)
    eplus = s.Matrix([0, 1, 0, -1])/s.sqrt(2)
    eminus = -i*s.Matrix([0, 1, 0, 1])/s.sqrt(2)
    E = s.kronecker_product(eplus, v).row_join(s.kronecker_product(eminus, v))
    assert E.H*E == s.eye(2)
    assert s.kronecker_product(g[3], s.eye(3))*E == E*s.diag(1, -1)
    m = -s.Rational(1, 6000)
    for tangent in [s.Rational(1, 100), s.Rational(1, 110)]:
        ct, st = cs(tangent)
        u = 2 + m - ct
        for h in [-s.Rational(1, 35), s.Integer(0), s.Rational(1, 35)]:
            ca, sa = cs(h)
            time_link = rz(cphi*ca-sphi*sa, sphi*ca+cphi*sa)
            transports = [time_frequency*time_link, rx(ct, st), ry(ct, st)]
            on_plane = (1+m)*s.eye(12)  # includes the spatial-3 local unit
            for a, T in enumerate(transports):
                on_plane += s.kronecker_product(Id, s.eye(3)-(T+T.H)/2)
                on_plane += s.kronecker_product(g[a], (T-T.H)/2)
            target = (u+1-ca)*s.eye(2) + s.Matrix([[0, sa], [-sa, 0]])
            assert (on_plane*E-E*target).applyfunc(s.simplify) == s.zeros(12, 2)
    print('Exact N_t=36 AP Fourier sector, full 12-dimensional spin-color Wilson symbol: '
          'two x/y angles and three temporal slab marks reduce to the periodic x3 recurrence.')


def check_mean_zero_projection():
    # Zero spatial sum and nonzero layer marginals; compensator outside support.
    marginal = [0, 0, 2, -2, 0, 0, 0, 0, 0]
    u = [s.Rational(1)]*len(marginal)
    u[2], u[6] = s.Rational(10001, 10000), s.Rational(10000, 10001)
    assert sum(marginal) == 0 and s.prod(u) == 1
    assert sum(w / a for w, a in zip(marginal, u)) == -s.Rational(2, 10001)
    print('Exact mean-zero spatial fixture: product-one x3 layer change gives '
          'weighted scalar response −2/10001.')


if __name__ == '__main__':
    check_slab()
    check_mean_zero_projection()
