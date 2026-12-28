"""Small exact super-polynomials used by the finite author checks.

The key is (odd bit set in increasing order, tuple of even exponents).
Coefficients commute. No symbolic rewriting or matrix rank oracle is used.
"""
from fractions import Fraction


def _add(out, key, value):
    if value:
        value += out.get(key, 0)
        if value:
            out[key] = value
        else:
            out.pop(key, None)


def sign(mask, i):
    """Koszul sign for left insertion/removal of odd letter number i."""
    return (-1)**(mask & ((1 << i)-1)).bit_count()


def wedge_sign(a, b):
    out = 1
    while a:
        bit = a & -a
        out *= (-1)**(b & (bit-1)).bit_count()
        a -= bit
    return out


class Poly(dict):
    """Sparse immutable-by-convention dictionary. The empty dict is zero."""

    def __add__(self, other):
        out = Poly(self)
        for key, value in other.items():
            _add(out, key, value)
        return out

    def __neg__(self):
        return Poly((key, -c) for key, c in self.items())

    def __sub__(self, other):
        return self + (-other)

    def __rmul__(self, number):
        return Poly((key, number*c) for key, c in self.items()) if number else Poly()

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return self.__rmul__(other)
        out = Poly()
        for (a, p), x in self.items():
            for (b, q), y in other.items():
                if not a & b:
                    key = (a | b, tuple(i+j for i, j in zip(p, q, strict=True)))
                    _add(out, key, wedge_sign(a, b)*x*y)
        return out

    def odd(self, i):
        bit = 1 << i
        return Poly(((m ^ bit, p), sign(m, i)*v)
                    for (m, p), v in self.items() if m & bit)

    def even(self, i):
        return Poly(((m, p[:i]+(p[i]-1,)+p[i+1:]), p[i]*v)
                    for (m, p), v in self.items() if p[i])

    def exp(self, n, limit):
        one = unit(n)
        out = term = one
        for j in range(1, limit+1):
            term = Fraction(1, j)*(self*term)
            if not term:
                break
            out = out + term
        return out


def unit(n):
    return Poly({(0, (0,)*n): 1})


def variables(n_odd, n_even):
    return ([Poly({(1 << i, (0,)*n_even): 1}) for i in range(n_odd)],
            [Poly({(0, (0,)*i+(1,)+(0,)*(n_even-i-1)): 1}) for i in range(n_even)])
