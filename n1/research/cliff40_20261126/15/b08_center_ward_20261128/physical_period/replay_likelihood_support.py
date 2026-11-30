"""Enclose the two-history Ward sign for every bounded likelihood on the 45 time origins."""

from fractions import Fraction as F

from replay_mass_curve import add, mul_const, num_tangent, parse_curve, records, ward
from replay_running_orbit_curves import mean_curve
from replay_running_origin_bias import enlarge
from replay_periods import cross, determinant
from replay_running_rows import read
from replay_wide_root import HERE, outward, projected


def hull(points):
    """Vertices and their realizable masks, ordered counterclockwise."""
    coordinates = {(x, y): mask for x, y, mask in points}
    ordered = [(x, y, coordinates[x, y]) for x, y in sorted(coordinates)]

    def half(seq):
        chain = []
        for point in seq:
            x, y, _ = point
            while len(chain) >= 2:
                a, b, _ = chain[-2]
                c, d, _ = chain[-1]
                if (c-a)*(y-b) > (d-b)*(x-a):
                    break
                chain.pop()
            chain.append(point)
        return chain

    if len(ordered) <= 1:
        return ordered
    return half(ordered)[:-1] + half(reversed(ordered))[:-1]


def polygon(rows, channel, low, high):
    """Minkowski sum of one segment per origin and a common rounding-error box."""
    vertices = [(0, 0, 0)]
    errors = [0, 0]
    for i, row in enumerate(rows):
        a, b, c, d = row[channel]
        x, y = (a+b)//2, (c+d)//2
        errors[0] += high*max(x-a, b-x)
        errors[1] += high*max(y-c, d-y)
        vertices = hull([(u+low*x, v+low*y, mask) for u,v,mask in vertices] +
                        [(u+high*x, v+high*y, mask | (1<<i)) for u,v,mask in vertices])
    return vertices, errors


def margin(rows, channel, low, high):
    # Both P and minus the determinant have the orientation y*u - x*v.
    first, (ex, ey) = polygon(rows, channel, low, high)
    second, (eu, ev) = polygon(rows, 1, low, high)
    value, mask_a, mask_b = min((y*u-x*v, a, b) for x,y,a in first for u,v,b in second)
    error = (max(abs(y) for _,y,_ in first)*eu + max(abs(u) for u,_,_ in second)*ey + ey*eu
             + max(abs(x) for x,_,_ in first)*ev + max(abs(v) for _,v,_ in second)*ex + ex*ev)
    return value-error, value+error, mask_a, mask_b


def as_integers(row):
    scale = 2**80
    return [tuple((x*scale)//1 if i%2==0 else -((-x*scale)//1)
                  for i,x in enumerate(channel)) for channel in row]


def common_minimum(rows, channel, low, high):
    """Fix each weight only when its partial derivative has a certified sign."""
    count = len(rows)
    def ordered(i, j):
        a, b = determinant(rows[i][channel], rows[j][1])
        return -b, -a
    terms = [[ordered(i,j) for j in range(count)] for i in range(count)]
    gradients = [[add(terms[i][j], terms[j][i]) for j in range(count)] for i in range(count)]
    weights = [(low, high)]*count
    while any(a<b for a,b in weights):
        updates = {}
        for i,(a,b) in enumerate(weights):
            if a==b:
                continue
            boxes = [cross(g,w) for g,w in zip(gradients[i],weights,strict=True)]
            if sum(box[0] for box in boxes)>0:
                updates[i] = low
            elif sum(box[1] for box in boxes)<0:
                updates[i] = high
        if not updates:
            raise ArithmeticError("An undecided weight remains in the common-likelihood minimum")
        for i, weight in updates.items():
            weights[i] = weight, weight
    mask = sum(1<<i for i, (w,_) in enumerate(weights) if w==high)
    def weighted(ch):
        return tuple(sum(w*row[ch][k] for (w,_),row in zip(weights,rows,strict=True))
                     for k in range(4))
    a,b = determinant(weighted(channel),weighted(1))
    return -b, -a, mask


def endpoints():
    fields = read([HERE/'ward_running_pilot.xz', HERE/'ward_running_orbit.xz'])
    for sign in (-1, 1):
        field = fields[45, 1, sign]
        assert set(field) == set(range(45))
        rows = [as_integers(enlarge(field[i])) for i in range(45)]
        for channel, target in ((2, 'P'), (0, '-D')):
            bounds = {
                (-1,2): ((1069,1070), (1070,1071)),
                (-1,0): ((1298,1299), (1319,1320)),
                (1,2): ((1091,1092), (1092,1094)),
                (1,0): ((1260,1261), (1278,1279)),
            }
            for verify, (safe, unsafe) in zip((margin, common_minimum), bounds[sign,channel],strict=True):
                assert verify(rows, channel, 1000, safe)[0] > 0
                _, upper, *masks = verify(rows, channel, 1000, unsafe)
                assert upper < 0
                print(sign, target, verify.__name__, 'ratio in thousandths:', safe, unsafe,
                      'high-weight masks:', *(hex(m) for m in masks))


def narrow_curves():
    radius = F(1, 2592)
    origins = {}
    for path in (HERE/'wide_mass_curves.xz', HERE/'ward_running_hot_curve.xz'):
        for _, raw in records(path, False):
            header = raw.splitlines()[0].split()
            if header[1:4] != [b'45', b'30004501', b'1']:
                continue
            key, curve = parse_curve(raw, radius=radius)
            assert key[:4] == (45, 30004501, 1, 48) and key[-1] not in origins
            assert (key[-1] == 0) == (path.name == 'wide_mass_curves.xz')
            origins[key[-1]] = curve
    assert set(origins) == set(range(45))
    return [origins[i] for i in range(45)]


def biased_root(curves):
    radius = F(1,2592)
    # Uniform time translation with probability 64/65; otherwise select origin 43.
    biased = mean_curve(curves, [64+45*(i==43) for i in range(45)])
    full_cap = (F(-1), F(1))
    values = projected(biased, full_cap)
    p, den = ward(values)
    # The broad-coordinate tube derivative bound also dominates the smaller
    # coordinate derivative since (1/2592)/(9/256) < 1.
    slope = mul_const(num_tangent(values, projected(biased,full_cap,True)), 1/radius)
    assert den[1] < 0 < slope[0]
    for m in (F(0), F(1,20000)):
        x = m/radius
        p, _ = ward(projected(biased, (x,x)))
        assert (p[1] < 0 if m==0 else p[0] > 0)
        print('m', m, 'P x 10^23', outward(p, 10**23))
    print('cap D x 10^18', outward(den,10**18), 'dP/dm x 10^15',outward(slope,10**15))


def cap_likelihood_threshold(curves):
    radius = F(1,2592)
    cap = (F(-1), F(1))
    mask = int('1cfc023db63d',16)
    rows = []
    for curve in curves:
        values = projected(curve,cap)
        rows.append(as_integers([values[i]+values[i+1] for i in (0,2,4)]))
    for high in (10798849,10799014):
        low = 10**7
        _, _, minimum_mask = common_minimum(rows,2,low,high)
        assert minimum_mask == mask
        biased = mean_curve(curves,[high if mask>>i & 1 else low for i in range(45)])
        denominators, slopes = [], []
        for j in range(8):
            cell = F(j,4)-1,F(j+1,4)-1
            values = projected(biased,cell)
            denominators.append(ward(values)[1])
            slopes.append(mul_const(num_tangent(values,projected(biased,cell,True)), 1/radius))
        slope_floor = min(x[0] for x in slopes)
        den_upper = max(x[1] for x in denominators)
        assert slope_floor>0 and den_upper<0
        minus = ward(projected(biased,(F(-1),F(-1))))[0]
        zero = ward(projected(biased,(F(0),F(0))))[0]
        if high==10798849:
            assert minus[0]>0
        else:
            assert minus[1]<0<zero[0]
        print('narrow cap R =', F(high,low), 'minimizing mask',hex(mask),
              'P(-1/2592) and P(0) x 10^24:',outward(minus,10**24),outward(zero,10**24),
              'dP/dm x 10^18 >', int(slope_floor*10**18),
              'D x 10^18 <', -((-den_upper*10**18)//1))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    endpoints()
    curves = narrow_curves()
    biased_root(curves)
    cap_likelihood_threshold(curves)
