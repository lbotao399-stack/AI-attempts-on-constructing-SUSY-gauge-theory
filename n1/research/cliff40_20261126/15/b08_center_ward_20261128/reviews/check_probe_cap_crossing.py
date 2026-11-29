"""Real-ball positivity over the entire mass and probe rectangle, python-flint 0.9.0."""
from math import comb

from flint import arb, arb_series, ctx
from check_finite_ward_endpoints import geometry


def primitive_rows(n, grid, mass):
    """Evaluate the six undifferentiated rows at all three times before differencing."""
    t = n//3
    times = (t-1, t, t+1)
    b = 1+mass
    zero = arb(12)/(n**4*2*(b**n+1))
    values = []
    for time in times:
        forward, backward = b**(n-time-1), b**(time-1)
        temporal, scalar = zero*(forward+backward), zero*(forward-backward)
        # Electric diagonal U, magnetic diagonal U, mixed H, and the two scalar rows.
        values.append([2*temporal, temporal, 0, 2*scalar, scalar])
    for (w, wilson, spatial, difference, magnetic, cb, sb, _, _, factor) in grid:
        b = 1+mass+w
        gap = ((w+mass)**2+spatial)/(2*b)
        sf = (gap*(2+gap)).sqrt()
        qb, qf = 1/(cb+sb), 1/(1+gap+sf)
        factor = factor/(b*(1+qf**n))
        scalar = (wilson+2*mass*(1+w)+mass**2)/(2*b*sf)
        electric = difference+magnetic
        for i, time in enumerate(times):
            nb, fb, nf, ff = qb**time, qb**(n-time), qf**time, qf**(n-time)
            temporal = factor*(nb+fb)*(nf+ff)
            mixing = factor*(nb-fb)*(nf-ff)*sb/sf
            fermion_scalar = factor*(nb+fb)*(nf-ff)*scalar
            v = values[i]
            v[0] += electric*temporal
            v[1] += magnetic*temporal
            v[2] += magnetic*mixing
            v[3] += electric*fermion_scalar
            v[4] += magnetic*fermion_scalar
    electric, magnetic, mixing, e_scalar, b_scalar = values[1]
    de, db, mix, d_es, d_bs = [(b-a)/2 for a,b in zip(values[0],values[2])]
    electric_probe = (-e_scalar, electric+mixing, de, -d_es, -de+mix, d_es)
    magnetic_probe = (b_scalar, magnetic+mixing, mix, 0, db-mix, d_bs)
    return electric_probe, magnetic_probe


def quadratics(electric, magnetic):
    def products(first, second):
        c1,c2,_,_,s1,s2 = first
        t1,t2 = second[2:4]
        return s2*t1-s1*t2, c1*t2-c2*t1
    p0,d0 = products(electric, electric)
    p2,d2 = products(magnetic, magnetic)
    pe,de = products(electric, magnetic)
    pb,db = products(magnetic, electric)
    return ((p0, (pe+pb)/2, p2), (d0, (de+db)/2, d2))


def bernstein_products(first, second):
    return [sum(comb(2,i)*comb(2,k-i)*first[i]*second[k-i]
                for i in range(max(0,k-2), min(2,k)+1))/comb(4,k)
            for k in range(5)]


def check_cell(n, grid, interval):
    jet = arb_series([interval,1],prec=2)
    ps, ds = quadratics(*primitive_rows(n, grid, jet))
    p, d = [v[0] for v in ps], [v[0] for v in ds]
    dp, dd = [v[1] for v in ps], [v[1] for v in ds]
    assert all(x>0 for x in d)
    dm = [a-b for a,b in zip(bernstein_products(dp,d),bernstein_products(p,dd))]
    d2 = bernstein_products(d,d)
    assert all(9*den < 10*num < 11*den for num,den in zip(dm,d2))
    def u_derivative_numerator(numerator, denominator):
        a,b,c = numerator
        A,B,C = denominator
        return [2*(b*A-a*B),c*A-a*C,2*(c*B-b*C)]
    center = interval.mid()
    pc,dc = quadratics(*primitive_rows(n,grid,center))
    derivative_jets = u_derivative_numerator(ps,ds)
    centered = u_derivative_numerator(pc,dc)
    recovered = [v+q[1]*(interval-center) for v,q in zip(centered,derivative_jets)]
    du = bernstein_products(recovered,[1,1,1])
    assert all(15*den < 10**6*num < 300*den for num,den in zip(du,d2))


def evaluate(coefficients, probe_weight):
    left = 1-probe_weight
    a,b,c = coefficients
    return a*left**2+2*b*left*probe_weight+c*probe_weight**2


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so every interval inequality is checked.")
    ctx.prec = 128
    cap = arb(1)/2592
    cells = 8
    for n in (36,39,42):
        grid = geometry(n)
        for i in range(cells):
            left, right = (2*i-cells)*cap/cells, (2*i+2-cells)*cap/cells
            check_cell(n, grid, left.union(right))
        numerator, _ = quadratics(*primitive_rows(n, grid, -cap))
        at_zero, _ = quadratics(*primitive_rows(n, grid, arb(0)))
        assert at_zero[0] > 0
        if n == 36:
            assert numerator[0] > 0
        elif n == 39:
            assert evaluate(numerator, arb(762548056)/10**9) < 0
            assert evaluate(numerator, arb(762548057)/10**9) > 0
        else:
            assert numerator[2] < 0
        print(f"N={n}, eight closed mass intervals and all probe weights: "
              "two strict partial derivatives, positive determinant and endpoint signs pass")


if __name__ == "__main__":
    main()
