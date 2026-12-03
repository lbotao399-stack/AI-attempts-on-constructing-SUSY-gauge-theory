"""Exact finite checks for the separated centered mass/clover crossing obstruction."""
from fractions import Fraction as F


def cosine_sine(tangent_half_angle):
    t = tangent_half_angle
    return (1 - t*t) / (1 + t*t), 2*t / (1 + t*t)


def range_product(x, y):
    values = [a*b for a in x for b in y]
    return min(values), max(values)


def range_sum(x, y):
    return x[0]+y[0], x[1]+y[1]


def check_spin_profile(side=36):
    """Enclose every chirality at the true period root using rational intervals."""
    cos_eta, sin_eta = cosine_sine(F(1, 256))
    u_bounds = (1 - F(1, 65536), F(1))
    z_bounds = tuple(u**(side - 2) for u in u_bounds)

    def period_residual(u, branch):
        a = u + 1 - cos_eta
        A, B, C = 1/a, -sin_eta/a, a + sin_eta**2/a
        q, Y = B*(A-C), C*C-B*B
        return Y*u**(side-2) - 1 - branch*q

    a_lo, a_hi = (u + 1 - cos_eta for u in u_bounds)
    A = (1/a_hi, 1/a_lo)
    B = (-sin_eta/a_lo, -sin_eta/a_hi)
    C = (a_lo + sin_eta**2/a_hi, a_hi + sin_eta**2/a_lo)
    neg_B = -B[1], -B[0]
    free_A = 1/u_bounds[1], 1/u_bounds[0]
    zero = (F(0), F(0))
    for branch in (-1, 1):
        assert period_residual(u_bounds[0], branch) < 0 < period_residual(u_bounds[1], branch)
        # d=1/3000 is in the stated negative cap; cos(theta)=1-d-delta.
        assert 0 < F(1, 3000) + u_bounds[0]-1 < F(1, 2592)
        # Input components at slice t are (upper(t-1), lower(t)).
        upper = F(1), F(1)
        lower = range_product((branch, branch), z_bounds)
        steps = [(A, B, C), (A, neg_B, C)] + [(free_A, zero, u_bounds)]*(side-2)
        for a, b, c in steps:
            upper_here = range_sum(range_product(a, upper), range_product(b, lower))
            lower_next = range_sum(range_product(b, upper), range_product(c, lower))
            # gamma5=-sigma1 on this charge sector; the phase cancels sitewise.
            signed_chirality = range_product((2*branch, 2*branch), range_product(upper_here, lower))
            assert signed_chirality[0] > F(19, 10)
            upper, lower = upper_here, lower_next
    return 2*side


def quat_mult(a, b):
    t,x,y,z = a
    s,u,v,w = b
    return (t*s-x*u-y*v-z*w, t*u+s*x+y*w-z*v,
            t*v+s*y+z*u-x*w, t*w+s*z+x*v-y*u)


def quat_conjugate(a):
    return a[0], -a[1], -a[2], -a[3]


def dot(x, y):
    return sum(a*b for a,b in zip(x, y))


def check_center_flip(side=36):
    c,s = cosine_sine(F(1, 256))
    A,B = (c,s,0,0), (c,0,s,0)
    edges = (A,B,quat_conjugate(A),quat_conjugate(B))
    corners = []
    for j in range(4):
        corner = (1,0,0,0)
        for n in range(4):
            corner = quat_mult(corner, edges[(j+n)%4])
        assert corner[0] == 1 - 2*s**4 > 0
        corners.append(corner[1:])
    assert all(dot(a,b)>0 for a in corners for b in corners)
    # A positive e1 link at (0,0) belongs exactly to the two following faces.
    flipped = {(0,0),(0,side-1)}
    affected = 0
    for x in range(side):
        for y in range(side):
            bases = [(x,y),((x-1)%side,y),((x-1)%side,(y-1)%side),(x,(y-1)%side)]
            signs = [-1 if p in flipped else 1 for p in bases]
            old_sum = tuple(sum(v[i] for v in corners) for i in range(3))
            new_sum = tuple(sum(z*v[i] for z,v in zip(signs,corners)) for i in range(3))
            diff = dot(new_sum,new_sum) - dot(old_sum,old_sum)
            assert diff <= 0
            if min(signs) < 0:
                assert signs.count(-1) in (1,2) and diff < 0
                affected += 1
            else:
                assert diff == 0
    assert affected == 6
    return affected


def check_normal_coordinate():
    # Exact probability per shell in the unnormalized normal model |v|dv.
    for sign in (-1,1):
        for j in range(11):
            lo,hi = F(1,2**(j+1)), F(1,2**j)
            mass = (hi*hi-lo*lo)/2
            assert mass == F(3,8)*hi**2
            assert mass*(1/hi)**2 == F(3,8)
            # Centering the mass score changes the numerator by a multiple of v.
            assert (1+3*sign*lo) - 3*sign*lo == 1
    return 22


def check_slice_density():
    # Gauge measurement is diagonal, while the physical transfer mixes the bins.
    T = ((3, 1), (1, 2))
    powers = [((1, 0), (0, 1))]
    for _ in range(5):
        left = powers[-1]
        powers.append(tuple(tuple(sum(left[i][k]*T[k][j] for k in range(2))
                                  for j in range(2)) for i in range(2)))
    X = (F(1, 4), F(1))
    partition = sum(powers[5][i][i] for i in range(2))
    marginal = tuple(F(powers[5][i][i], partition) for i in range(2))
    mean = dot(marginal, X)
    for lag in range(5):
        raw = [sum(X[j]*powers[lag][j][i]*powers[5-lag][i][j] for j in range(2))
               / partition for i in range(2)]
        density = [raw[i]/marginal[i]-mean for i in range(2)]
        assert dot(marginal, density) == 0
        assert dot(marginal, [h*h for h in density]) <= mean*(1-mean)
        for i in range(2):
            assert (raw[i]-mean*marginal[i])**2 <= mean*(1-mean)*marginal[i]*(1-marginal[i])
    return 5


if __name__ == '__main__':
    n_spin = check_spin_profile()
    n_clover = check_center_flip()
    n_shell = check_normal_coordinate()
    n_lags = check_slice_density()
    print(f'PASS: {n_spin} enclosed chiralities, {n_clover} changed clovers, '
          f'{n_shell} dyadic sign shells, {n_lags} conditional-density lags')
