"""Real displacement alignment, loss filtration and two upper pivots."""
from fractions import Fraction as Q
from itertools import product


def check_chart():
    count = 0
    for a, b, c, d in product(range(-3, 4), repeat=4):
        u, v = complex(a, b), complex(c, d)
        radius2 = a*a+b*b+c*c+d*d
        if not radius2:
            continue
        row1 = u.conjugate(), v.conjugate()
        row2 = -v, u
        assert row1[0]*u+row1[1]*v == radius2
        assert row2[0]*u+row2[1]*v == 0
        assert sum(x*y.conjugate() for x, y in zip(row1, row2)) == 0
        assert row1[0]*row2[1]-row1[1]*row2[0] == radius2
        assert Q(radius2)**(6+6-12) == 1
        count += 1
    return count


def size(loss):
    return 0 if loss == 0 else 1 if loss <= 1 else 2


def check_losses():
    for i, k in product(range(-10, 11), repeat=2):
        m = i+k
        if m <= 0:
            continue
        leading = (i == 0 or k == 0 or (i, k) == (1, 1))
        assert (size(i)+size(k) == min(m, 2)) == leading
    for i, k in product(range(3), repeat=2):
        for b in range(5):
            power = 4-i-k+size(i+k-b)
            assert power >= min(4-b, 2)
            if b >= 2 and i+k < b:
                assert power > 4-b
    # Upper two rows can be solved together. The outgoing estimate uses
    # that a return from b=0,1,2 has to raise the number of even letters.
    for b in range(3):
        for upper in (3, 4):
            assert 2+size(b-upper) >= 3
    # The discarded gauge-change terms in the detector have order >= 3.
    for b, out in product((4, 3), (2, 3, 4)):
        loss = b-out
        err = loss+1 if loss >= 0 else 1
        assert (4-b)+err+(out-2) >= 3


def check_two_pivots():
    # Independent finite chain with nonzero off-diagonal terms in both
    # directions and a first-small image in the lower block.
    for n, a, b, c in product((9, 21, 80), range(-2, 3), range(-2, 3), range(-2, 3)):
        h = Q(1, n)
        f3, f4 = Q(2), Q(-4)
        # Boundary columns with row (h^2 f4, h f3, 1, 0).
        da = [1+h, a*h, -h*h*(f4*(1+h)+f3*a), 0]
        db = [b*h, 1-h, -h*(h*h*f4*b+f3*(1-h)), 0]
        small = [0, 0, c*h*h, h]
        v = [a*x+b*h*y+h*z for x, y, z in zip(da, db, small)]
        v[2] += Q(3, 4)*h*h
        det = da[0]*db[1]-da[1]*db[0]
        ka = (v[0]*db[1]-v[1]*db[0])/det
        kb = (v[1]*da[0]-v[0]*da[1])/det
        assert ka == a and kb == b*h
        raw = v[2]+h*f3*v[1]+h*h*f4*v[0]
        y = [z-ka*x-kb*q for z, x, q in zip(v, da, db)]
        assert y[:2] == [0, 0] and y[2] == raw
        assert (raw-c*h*y[3])/(h*h) == Q(3, 4)
        assert abs(raw/(h*h)-Q(3, 4)) <= 2*h


if __name__ == "__main__":
    check_losses()
    check_two_pivots()
    print("Chart and two ordered subtractions passed on", check_chart(), "directions")
