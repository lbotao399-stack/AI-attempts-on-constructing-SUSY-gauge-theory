"""Check exact noncommuting trial plaquettes and global constants."""

from fractions import Fraction


def multiply(a, b):
    ar, ax, ay, az = a
    br, bx, by, bz = b
    return (ar*br-ax*bx-ay*by-az*bz, ar*bx+ax*br+ay*bz-az*by,
            ar*by+ay*br+az*bx-ax*bz, ar*bz+az*br+ax*by-ay*bx)


def inverse(q):
    return (q[0], *(-x for x in q[1:]))


def commutator(a, b):
    return multiply(multiply(multiply(a, b), inverse(a)), inverse(b))


def main():
    for n in range(4, 21):
        t = Fraction(1, n)
        u, c = 2*t/(1+t*t), (1-t*t)/(1+t*t)
        edges = [(c, u, 0, 0), (c, 0, u, 0), (c, 0, 0, u)]
        x, y = commutator(*edges[:2]), commutator(*edges[1:])
        k, l = 2*c*u**3, 2*c*c*u*u
        assert x == (1-2*u**4, k, -k, l)
        assert y == (1-2*u**4, l, k, -k)
        size = sum(v*v for v in x[1:])
        overlap = abs(sum(a*b for a, b in zip(x[1:], y[1:]))) / size
        assert overlap == u*u/(1+u*u)
        assert 4*size*(1-overlap) == 16*u**4*(1-u*u) >= 12*u**4
    assert 3*(2+Fraction(4,64))**2 == Fraction(3267,256) < 13
    assert Fraction(9,32*16) == Fraction(9,512)
    print('PASS: 17 exact noncommuting SU(2) trials; plaquette alignment, '
          'uniform fine gap and entropy constants.')


if __name__ == '__main__':
    main()
