"""Exact finite checks of the Wilson period matrix, magnetic clovers and center signs."""

from fractions import Fraction
from itertools import product


def cosine_sine(tangent_half_angle):
    denominator = 1 + tangent_half_angle**2
    return (1 - tangent_half_angle**2) / denominator, 2 * tangent_half_angle / denominator


def quaternion_product(left, right):
    a, x, y, z = left
    b, u, v, w = right
    return (a*b - x*u - y*v - z*w, a*u + b*x + y*w - z*v,
            a*v + b*y + z*u - x*w, a*w + b*z + x*v - y*u)


def conjugate(rotation):
    a, x, y, z = rotation
    return a, -x, -y, -z


def face_corners(first, second):
    sides = first, second, conjugate(first), conjugate(second)
    corners = []
    for offset in range(4):
        face = (1, 0, 0, 0)
        for i in range(4):
            face = quaternion_product(face, sides[(offset + i) % 4])
        corners.append(face)
    return corners


def check_clovers():
    for x, z in product((Fraction(1, 13), Fraction(2, 7)), (Fraction(-1, 19), Fraction(3, 17))):
        # x,z are tangents of a quarter angle; the quaternion uses the half angle.
        cx, sx = cosine_sine(x)
        cz, sz = cosine_sine(z)
        corners = face_corners((cx, sx, 0, 0), (cz, 0, 0, sz))
        sine_x = 2 * cx * sx
        sine_z = 2 * cz * sz
        assert tuple(sum(face[j] for face in corners) for j in (1, 2, 3)) == (0, -2*sine_x*sine_z, 0)
        assert 1 - corners[0][0] == 2 * sx**2 * sz**2
        electric = face_corners((cz, 0, 0, sz), (cx, sx, 0, 0))
        lower = tuple(electric[0][j]+electric[3][j] for j in (1, 2, 3))
        upper = tuple(electric[1][j]+electric[2][j] for j in (1, 2, 3))
        cosine_z = cz**2 - sz**2
        assert lower == (sine_x*(cosine_z-1), sine_x*sine_z, 0)
        assert upper == (sine_x*(1-cosine_z), sine_x*sine_z, 0)
        assert lower[0]*upper[1] != upper[0]*lower[1]



def check_spin_blades():
    # Euclidean gamma generators: reorder a word and cancel identical pairs.
    # The incoming charge satisfies gamma1 gamma2 = -i.
    def canonical(word):
        inversions = sum(a > b for i, a in enumerate(word) for b in word[i+1:])
        odd = tuple(a for a in range(4) if word.count(a) % 2)
        return (-1)**inversions, odd

    gamma5 = (0, 1, 2, 3)
    source, electric = (1, 3), (0, 1)
    # Both words omit the barred source's common minus sign.
    assert canonical(gamma5 + source + electric) == (1, (1, 2))
    assert canonical(gamma5 + source + (0,) + electric) == (-1, (0, 1, 2))


def apply(matrix, vector):
    return tuple(sum(row[j] * vector[j] for j in range(2)) for row in matrix)


def period_data(delta, cosine_eta, sine_eta, side):
    u = 1 + delta
    a = u + 1 - cosine_eta
    A, B, C = 1/a, -sine_eta/a, a + sine_eta**2/a
    X, Y, q = A**2 - B**2, C**2 - B**2, B*(A-C)
    z = u ** (side - 2)
    assert A*C - B**2 == X*Y + q**2 == 1
    return A, B, C, X, Y, q, z


def check_period(side, branch):
    cosine_eta, sine_eta = cosine_sine(Fraction(1, 256))

    def residual(delta):
        *_, Y, q, z = period_data(delta, cosine_eta, sine_eta, side)
        return Y*z - 1 - branch*q

    lo, hi = Fraction(-1, 65536), Fraction(0)
    assert residual(lo) < 0 < residual(hi)
    for _ in range(35):
        mid = (lo + hi) / 2
        if residual(mid) > 0:
            hi = mid
        else:
            lo = mid
    assert residual(lo) <= 0 <= residual(hi)
    for delta in (lo, hi):
        A, B, C, X, Y, q, z = period_data(delta, cosine_eta, sine_eta, side)
        assert q > 0
        u = 1 + delta
        for initial in ((1, 0), (0, 1)):
            vector = initial
            for time in range(side):
                if time < 2:
                    off = B if time == 0 else -B
                    step = ((A, off), (off, C))
                else:
                    step = ((1/u, 0), (0, u))
                vector = apply(step, vector)
            assert vector == apply(((X/z, q/z), (-q*z, Y*z)), initial)
        assert (2-X/z-Y*z)*Y*z == q**2-(Y*z-1)**2

    # Enclose the spin trace for every root inside the rational bracket. If the
    # initial step vector is (1, branch*z), the site's two components at zero
    # are (A+branch*B*z, branch*z). At a free slice l>=2 they are
    # (u^(N-l-1), branch*u^(l-2)) by backward transport from the periodic end.
    u_lo, u_hi = 1 + lo, 1 + hi
    a_lo, a_hi = u_lo + 1 - cosine_eta, u_hi + 1 - cosine_eta
    z_lo, z_hi = u_lo**(side-2), u_hi**(side-2)
    numerator = sorted((1 - branch*sine_eta*z_lo, 1 - branch*sine_eta*z_hi))
    x0_lo, x0_hi = numerator[0] / a_hi, numerator[1] / a_lo
    for lag in (side//3, side//3+1):
        first = (x0_lo * u_lo**(lag-2), x0_hi * u_hi**(lag-2))
        second = (z_lo * u_lo**(side-lag-1), z_hi * u_hi**(side-lag-1))
        chiral_lower = first[0] + second[0]
        mixed_upper = max(abs(first[1]-second[0]), abs(second[1]-first[0]))
        assert chiral_lower > Fraction(19, 10)
        assert 100*mixed_upper < chiral_lower

        # The second crossing uses identical electric/magnetic color phases
        # in its two projections. Its gamma0 spin overlap must stay nonzero.
        upper = (x0_lo*u_lo**(side-lag-1), x0_hi*u_hi**(side-lag-1))
        lower = (z_lo*u_lo**(lag-2), z_hi*u_hi**(lag-2))
        assert upper[0]+lower[0] > Fraction(19, 10)
        projected = (upper[0]-lower[1], upper[1]-lower[0])
        assert min(-branch*value for value in projected) > Fraction(1, 256)
    return lo, hi


def check_walsh(side, lag, electric_base=None):
    # Each selected link occurs as a factor of a plaquette sign. A monomial
    # in eight such signs survives multiplication by their full product and
    # uniform averaging exactly when its parity mask is 255.
    def moved(site, axis, amount):
        updated = list(site)
        updated[axis] = (updated[axis] + amount) % side
        return tuple(updated)

    def boundary(face):
        site, i, j = face
        return ((site, i), (moved(site, i, 1), j), (moved(site, j, 1), i), (site, j))

    source = ((0, 0, 0, 0), 1, 3)
    if electric_base is None:
        sink = ((lag, 0, 0, 0), 1, 3)
    else:
        sink = ((electric_base, 0, 0, 0), 0, 1)
    positions = boundary(source) + boundary(sink)
    bits = {position: 1 << i for i, position in enumerate(positions)}
    assert len(bits) == 8

    # Enumerate all and only squares touching at least one distinguished edge.
    candidates = set()
    for site, axis in bits:
        for other in range(4):
            if axis != other:
                for base in (site, moved(site, other, -1)):
                    candidates.add((base, min(axis, other), max(axis, other)))
    faces = {face: sum(bits.get(edge, 0) for edge in boundary(face)) for face in candidates}
    selected = [(f, g) for f, mf in faces.items() for g, mg in faces.items() if mf ^ mg == 255]
    assert set(selected) == {(source, sink), (sink, source)}

    def slices(face):
        base = face[0][0]
        return (base, (base+1) % side) if face[1] == 0 else (base,)

    lags = {(v-u) % side for f, g in selected for u in slices(f) for v in slices(g)}
    eligible = ({side//3-1, side//3, side//3+1} if electric_base is None
                else {side//3-1, side//3+1})
    assert lags & eligible == {lag}



if __name__ == "__main__":
    check_clovers()
    check_spin_blades()
    for n in (36, 39, 45, 48):
        minus = check_period(n, -1)
        plus = check_period(n, 1)
        assert minus[1] < plus[0]
        for separation in (n//3, n//3 + 1):
            check_walsh(n, separation)
        for base in (n//3, n//3+1):
            check_walsh(n, n//3+1, electric_base=base)
        print(f"N={n}: disjoint root brackets, magnetic and electric spin bounds, four center characters")
    print("Four-corner SU(2) clovers and Wilson prices passed in exact rational arithmetic.")
