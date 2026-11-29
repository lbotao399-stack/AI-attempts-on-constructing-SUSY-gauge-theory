"""Complete electric and magnetic probe rows on the compact finite grid."""
from itertools import combinations

import sympy as sp
from flint import arb, arb_series, ctx
from check_finite_ward_endpoints import geometry
from check_period_six_contact import spin_weights

def quotient(period, modes, mass):
    """(10)-(15), including the compact zero mode and both thermal images."""
    t = period // 3
    b = 1+mass
    near, far = b**(period-t-1), b**(t-1)
    divisor = 2*(b**period+1)
    temporal, scalar = (near+far)/divisor, (near-far)/divisor
    change = (b-1/b)/2
    d_temporal, d_scalar = -change*scalar, -change*temporal
    factor = arb(12)/period**4
    # Full electric and magnetic probe columns from the compact harmonic mode.
    e1,e2 = -2*factor*scalar, 2*factor*temporal
    b1,b2 = factor*scalar, factor*temporal
    et1,et2 = 2*factor*d_temporal, -2*factor*d_scalar
    bt1, bt2 = 0, 0
    es1,es2 = -2*factor*d_temporal,2*factor*d_scalar
    bs1,bs2 = factor*d_temporal, factor*d_scalar
    for (w, wilson, spatial, difference, magnetic, cosh_b, sinh_b,
         boson_sum, boson_diff, spatial_factor) in modes:
        b = 1+w+mass
        gap = ((w+mass)**2+spatial)/(2*b)
        cosh_f = 1+gap
        sinh_f = (gap*(2+gap)).sqrt()
        near = 1/(cosh_f+sinh_f)**t
        far = near*near
        factor = spatial_factor/(b*(1+near*far))
        fermion_sum, fermion_diff = near+far, near-far
        a = (wilson+2*mass*(1+w)+mass**2)/(2*b*sinh_f)
        r = sinh_b/sinh_f
        x, y = boson_sum*fermion_sum, boson_diff*fermion_diff
        z, mixed = boson_sum*fermion_diff, boson_diff*fermion_sum
        dx = sinh_b*cosh_f*mixed + cosh_b*sinh_f*z
        dy = sinh_b*cosh_f*z + cosh_b*sinh_f*mixed
        dz = sinh_b*cosh_f*y + cosh_b*sinh_f*x
        electric = difference+magnetic
        e1 -= factor*electric*a*z
        b1 += factor*magnetic*a*z
        e2 += factor*(electric*x+magnetic*r*y)
        b2 += factor*magnetic*(x+r*y)
        et1 -= factor*electric*dx
        et2 += factor*electric*a*dz
        bt1 -= factor*magnetic*r*dy
        es1 += factor*(electric*dx-magnetic*r*dy)
        es2 -= factor*electric*a*dz
        bs1 -= factor*magnetic*(dx-r*dy)
        bs2 -= factor*magnetic*a*dz
    ed = e1*et2-e2*et1
    bd = b1*bt2-b2*bt1
    for det in (ed, bd):
        assert (det[0] if isinstance(det, arb_series) else det) > 0
    return (es2*et1-es1*et2)/ed, (bs2*bt1-bs1*bt2)/bd

def verify_column_traces():
    planes = list(combinations(range(4), 2))
    h = sp.symbols("h0:4", real=True)
    sine = (0, *sp.symbols("s1:4", real=True))
    sb, gp, gm, mh, u, hf = sp.symbols("sb gp gm mh u hf", real=True)
    curl = sp.zeros(6, 4)
    for i, (axis, other) in enumerate(planes):
        if axis == 0:
            curl[i, 0] = -h[0]*sine[other]
            curl[i, other] = sp.I*h[other]*sb
        else:
            curl[i, axis] = -h[axis]*sine[other]
            curl[i, other] = h[other]*sine[axis]
    gram = curl*curl.T
    electric = sum(h[i]**2*sb**2-h[0]**2*sine[i]**2 for i in range(1, 4))
    magnetic = sum(h[j]**2*sine[i]**2+h[i]**2*sine[j]**2
                   for i,j in combinations(range(1, 4), 2))
    cross = magnetic*sb*gm*hf
    expected = [
        (-electric*gp*mh, electric*gp*u+cross, electric*gp*u, -electric*gp*mh,
         -electric*gp*u+cross, electric*gp*mh),
        (magnetic*gp*mh, magnetic*gp*u+cross, cross, 0,
         magnetic*gp*u-cross, magnetic*gp*mh)]
    spin = [mh, u, *[hf*sine[i] for i in range(1,4)]]
    for magnetic_probe in (False, True):
        for row, target in zip(spin_weights(), expected[magnetic_probe]):
            total = 0
            for k, entries in enumerate(row):
                for i, j, v in entries:
                    if (planes[j][0] != 0) == magnetic_probe:
                        entry = (gp*sp.re(gram[i,j]) if k < 2 else -gm*sp.im(gram[i,j]))
                        total += 3*v*spin[k]*entry
            assert sp.expand(total-12*target) == 0


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so every interval inequality is checked.")
    ctx.prec = 128
    verify_column_traces()
    cap = arb(1)/2592
    jet = arb_series([(-cap).union(cap), 1], prec=2)
    root_boxes = {36: (None, None), 39: ((-322193, -322192), None),
                  42: ((-236107, -236106), (-303903, -303902))}
    full_boxes = {39: (-360841, -360840), 42: (-265249, -265248)}
    split = {39: ((-39, -38), (51, 52)), 42: ((-30, -29), (39, 40))}
    for period, brackets in root_boxes.items():
        modes = geometry(period)
        derivatives = quotient(period, modes, jet)
        assert all(97 < 100*x[1] < 104 for x in derivatives)
        for column, bracket in enumerate(brackets):
            if bracket is None:
                assert quotient(period, modes, -cap)[column] > 0
            else:
                left, right = bracket
                assert quotient(period, modes, arb(left)/10**9)[column] < 0
                assert quotient(period, modes, arb(right)/10**9)[column] > 0
        if period in full_boxes:
            left, right = full_boxes[period]
            interval = (arb(left)/10**9).union(arb(right)/10**9)
            for value, (low, high) in zip(quotient(period, modes, interval), split[period]):
                assert low < 10**6*value < high
        print(f"N={period}: both slopes, determinants, root counts and stated brackets pass")


if __name__ == "__main__":
    main()
