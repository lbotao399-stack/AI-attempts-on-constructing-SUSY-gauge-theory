"""Exact bounds for the first-cutoff moment rule and the pure Wilson partition."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial


def exp_bounds(x, order=300):
    """Lower sum and geometric upper tail for positive rational x."""
    term = total = Q(1)
    for j in range(1, order + 1):
        term *= x / j
        total += term
    assert 0 <= x < order + 2
    return total, total + term * x / (order + 1) / (1 - x / (order + 2))


def haar_series(s, derivative=False):
    """Positive series for the SU(2) Haar integral of exp(sq), or its derivative."""
    h = s / 2
    offset = 1 + int(derivative)
    term = total = h / 2 if derivative else Q(1)
    for j in range(1, 141):
        term *= h * h / (j * (j + offset))
        total += term
    ratio = h * h / (141 * (141 + offset))
    assert 0 < ratio < 1
    return total, total + term * ratio / (1 - ratio)


def check_weight():
    volume = 36**4
    upper = Q(717, 50)
    assert exp_bounds(upper / 4, 15)[0] > 36
    h = upper / 2
    assert h*h < 57 and exp_bounds(Q(1), 8)[1] < 3
    error = 36**4 * (upper**121 / factorial(121) / (1 - upper / 122)
                     + 6 * h**56 / factorial(56) / (1 - h / 57))
    assert error < Q(1, 2**66)
    spread = 1 / (1 - 12 * volume * Q(1, 2**66))
    assert (spread-1)**2 / (4*spread) < Q(1, 2**84)
    degree = 6*55 + 10
    half = degree // 2
    points = 2*half**2 + 2*half + 1
    assert (points, points*((half+2)//2)) == (58141, 5000126)
    for i in range(-degree, degree+1):
        for j in range(-degree+abs(i), degree-abs(i)+1):
            assert ((half*i-(half+1)*j) % points == 0) == (i == j == 0)


def check_pressure():
    volume = 36**4
    beta_lo, beta_hi = Q('14.33407575'), Q('14.33407576')
    assert exp_bounds(beta_lo / 4)[1] < 36 < exp_bounds(beta_hi / 4)[0]
    chords = Q(3*volume + 1, volume)
    faces = Q(3*volume - 3, volume)
    s = Q(83)
    h_lo, h_hi = haar_series(s)
    y_num_lo, y_num_hi = haar_series(s, derivative=True)
    y_lo, y_hi = Q('.9819828118'), Q('.9819828120')
    assert y_lo*h_hi < y_num_lo and y_num_hi < y_hi*h_lo
    log_z_lo = Q('-6.858597846')
    assert h_lo > exp_bounds(s + log_z_lo)[1]
    energy = 6 - (6-Q(6,volume))*y_lo**3 - Q(6,volume)*y_lo**4
    lower = chords*(log_z_lo + s*(1-y_hi)) - beta_hi*energy
    cover_s_lo = Q('28.66816855')
    assert cover_s_lo < 6*beta_lo/faces
    log_z_hi = Q('-5.27278859')
    assert haar_series(cover_s_lo)[1] < exp_bounds(cover_s_lo + log_z_hi)[0]
    upper = faces*log_z_hi
    assert lower > Q('-20.655') and upper < Q('-15.818')
    epsilon = Q(1, 2**66)
    # log(1-epsilon) >= -epsilon/(1-epsilon); log(1+epsilon) <= epsilon.
    assert 2*lower - 12*epsilon/(1-epsilon) > Q('-41.311')
    assert 2*upper + 12*epsilon < Q('-31.635')
    print('Exact per-site pure Wilson log partition in (-20.655,-15.818).')
    print('Exact per-site two-history polynomial log mass in (-41.311,-31.635).')


def check_replica_moments():
    masses = [Q(1,5), Q(1,3), Q(7,15)]
    rows = [(-2,1,3,0), (4,-3,2,-5), (1,2,-1,6)]
    def mean(f):
        return sum(p*f(*row) for p,row in zip(masses,rows))
    a,b,c,d = [sum(p*r[i] for p,r in zip(masses,rows)) for i in range(4)]
    first = a*d-b*c
    second = (mean(lambda a,b,c,d:a*a)*mean(lambda a,b,c,d:d*d)
              + mean(lambda a,b,c,d:b*b)*mean(lambda a,b,c,d:c*c)
              - 2*mean(lambda a,b,c,d:a*b)*mean(lambda a,b,c,d:c*d))
    readings = [(p*q, u[0]*v[3]-u[1]*v[2])
                for p,u in zip(masses,rows) for q,v in zip(masses,rows)]
    assert first == sum(p*x for p,x in readings)
    assert second == sum(p*x*x for p,x in readings)
    b_bound = Q(7,4)
    delta_sq = (b_bound-1)**2/(4*b_bound)
    for tilt in product((Q(1), Q(5,4), b_bound), repeat=len(rows)):
        norm = sum(p*r for p,r in zip(masses,tilt))
        assert sum(p*(r-norm)**2 for p,r in zip(masses,tilt)) <= delta_sq*norm**2
        for v in ((1,0), (0,1), (-2,3)):
            for ell in ((1,0), (0,1), (3,-2)):
                values = [ell[0]*(r[0]*v[0]+r[2]*v[1])
                          + ell[1]*(r[1]*v[0]+r[3]*v[1]) for r in rows]
                mu = sum(p*x for p,x in zip(masses,values))
                shift = sum(p*t*(x-mu) for p,t,x in zip(masses,tilt,values))/norm
                assert shift**2 <= delta_sq * sum(p*(x-mu)**2 for p,x in zip(masses,values))


def check_periodic_seam():
    # Exhaust a 2x2 tree-gauge torus over the noncommutative permutation group S3.
    group = list(permutations(range(3)))
    table = [[group.index(tuple(p[i] for i in q)) for q in group] for p in group]
    inv = [row.index(0) for row in table]
    outcomes = set()
    for u,v,w,x,y in product(range(6), repeat=5):
        # Spatial zero-slice edges I,u; next slice v,w. Temporal wrap links x,y.
        first = v
        second = table[w][inv[u]]
        seam = table[table[x][inv[y]]][inv[v]]
        outcomes.add((first,second,seam,x,u))
    assert len(outcomes) == len(group)**5
    n, count = 36, 0
    for dim in range(2,5):
        count += (dim-1)*(n-1)*n**(dim-1) + n**(dim-1)-1
        assert count == (dim-1)*(n**dim-1)
    print('All 7,776 noncommutative seam-coordinate changes distinct.')


if __name__ == '__main__':
    check_weight()
    check_replica_moments()
    check_periodic_seam()
    check_pressure()
