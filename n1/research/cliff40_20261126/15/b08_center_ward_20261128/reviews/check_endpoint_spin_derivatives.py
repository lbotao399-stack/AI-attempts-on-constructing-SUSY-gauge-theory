"""Exact temporal-spin Schur reduction in the charged six-slice Wilson block."""
from sympy import I, Matrix, Rational, diag, eye, zeros

from check_temporal_windings import shifts


def verify():
    mass = Rational(1, 2592)
    phases = [(1,0), (0,1), (-1,0), (0,-1), (1,0), (-1,0)]
    period = len(phases)
    spin = Matrix([[0,1], [1,0]])
    spatial = diag(*[((2+mass-cosine)*eye(2)+I*sine*spin) for cosine,sine in phases])
    indices = [[2*time+component for time in range(period)] for component in range(2)]
    plus, minus = indices
    h = diag(*(2+mass-cosine for cosine,_ in phases))
    c = diag(*(I*sine for _,sine in phases))
    for seam in (-1, 1):
        temporal = shifts(period, seam)
        a, b = [h-temporal.extract(index, index) for index in indices]
        d = spatial-temporal
        assert d.extract(plus,minus) == c and d.extract(minus,plus) == -c.H
        g = d.inv()
        backward = b.inv()
        effective = (a+c*backward*c.H).inv()
        assert effective == g.extract(plus,plus)
        assert -effective*c*backward == g.extract(plus,minus)
        assert backward*c.H*effective == g.extract(minus,plus)
        assert backward-backward*c.H*effective*c*backward == g.extract(minus,minus)
        step = h.inv()*temporal.extract(minus,minus)
        before_wrap = sum(((step**j)*h.inv() for j in range(period-2)),zeros(period))
        assert before_wrap[2,0] == 0 and ((step**(period-2))*h.inv())[2,0] != 0
    for n in range(12,33):
        t = n//3
        for c in range(3*n):
            d = min((t+c) % n, (-(t+c)) % n)
            if 2*c<=n-2*t:
                assert c+d==t+2*c
            elif c<=n-t:
                assert c+d==n-t
            else:
                assert c+d>=c
    print('Both real seams, all four Schur blocks, first wrap and double-end distance estimates passed.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
