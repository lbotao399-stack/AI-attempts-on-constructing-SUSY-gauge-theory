"""Check the first winding and spatial-mode marking on a charged Wilson block."""
from sympy import I, Matrix, Rational, diag, eye, zeros


def shifts(period, seam):
    shift = zeros(2*period)
    for time in range(period):
        forward = (time+1) % period
        backward = (time-1) % period
        shift[2*time, 2*backward] = seam if time == 0 else 1
        shift[2*time+1, 2*forward+1] = seam if forward == 0 else 1
    return shift


def verify():
    # The two-dimensional Clifford block is gamma_0=sigma_3, gamma_1=sigma_1.
    # In a charged adjoint Cartan sector the spatial phase is allowed to vary by slice.
    period = 6
    sink = 2
    mass = Rational(1,2592)
    sigma1 = Matrix([[0, 1], [1, 0]])
    phases = [(1,0), (0,1), (-1,0), (0,-1), (1,0), (-1,0)]
    spatial = [((2+mass-cosine)*eye(2)+I*sine*sigma1) for cosine,sine in phases]
    inverse = diag(*(matrix.inv() for matrix in spatial))
    high = diag(*(eye(2) if cosine < 1 else zeros(2) for cosine, _ in phases))
    low = eye(2*period)-high
    periodic = shifts(period, 1)
    antiperiodic = shifts(period, -1)
    # Interleave spinor components within each time slice.
    pstep, astep = inverse*periodic, inverse*antiperiodic
    ppower = apower = eye(2*period)
    coefficients = [inverse*low, inverse*high]
    first_trace = first_open = None
    for order in range(period+1):
        if first_trace is None and ppower.trace() != apower.trace():
            first_trace = order
        periodic_block = (ppower*inverse)[2*sink:2*sink+2, :2]
        anti_block = (apower*inverse)[2*sink:2*sink+2, :2]
        if first_open is None and periodic_block != anti_block:
            first_open = order
        assert sum(coefficients, zeros(2*period)) == apower*inverse
        if order == period:
            break
        previous = coefficients
        coefficients = [zeros(2*period) for _ in range(len(previous)+1)]
        for degree, term in enumerate(previous):
            coefficients[degree] += low*astep*term
            coefficients[degree+1] += high*astep*term
        ppower, apower = pstep*ppower, astep*apower
    assert first_trace == period and first_open == period-sink
    for seam in (periodic, antiperiodic):
        actual = (diag(*spatial)-seam).inv()
        assert (eye(2*period)-inverse*seam)*actual == inverse
    print('Vacuum first winding 6, open first winding 4, all seven marked sums and both resolvents passed.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
