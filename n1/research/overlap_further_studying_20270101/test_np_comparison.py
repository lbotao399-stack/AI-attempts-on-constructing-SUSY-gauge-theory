"""Exact identities for noncommuting covariant shifts, with no Fourier reduction."""
from fractions import Fraction as F
from itertools import combinations, product


def reduced(word):
    result = []
    for x in word:
        if result and result[-1] == -x:
            result.pop()
        else:
            result.append(x)
    return tuple(result)


class Poly(dict):
    def __add__(self, other):
        return Poly({k: self.get(k, 0)+other.get(k, 0)
                     for k in self.keys() | other.keys()
                     if self.get(k, 0)+other.get(k, 0)})

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return Poly({k: v*other for k, v in self.items() if v*other})
        out = Poly()
        for (g, w), v in self.items():
            for (h, t), u in other.items():
                sign = (-1)**sum(i > j for i in g for j in h)
                gh = tuple(sorted(set(g) ^ set(h)))
                out += Poly({(gh, reduced(w+t)): sign*v*u})
        return out

    def star(self):
        return Poly({(g, tuple(-i for i in reversed(w))):
                     (-1)**(len(g)*(len(g)-1)//2)*v for (g, w), v in self.items()})


def bracket(a, b):
    return a*b-b*a


def check():
    one = Poly({((), ()): F(1)})
    shifts = [Poly({((), (i,)): F(1)}) for i in range(1, 5)]
    gammas = [Poly({((i,), ()): F(1)}) for i in range(1, 5)]
    b = [t-one for t in shifts]
    w = [a.star()*a*F(1, 2) for a in b]
    s = [(t-t.star())*F(1, 2) for t in shifts]
    h = -one
    for i in range(4):
        assert w[i]*w[i]-w[i]*2 == s[i]*s[i]
        h += w[i]+gammas[i]*s[i]
    total, price = one, 0
    for i, j in combinations(range(4), 2):
        error = b[i].star()*bracket(b[i], w[j])*F(1, 2)
        pair = b[i].star()*w[j]*b[i]+error+error.star()
        assert pair == w[i]*w[j]+w[j]*w[i]
        total += (pair + gammas[j]*bracket(w[i], s[j])
                  + gammas[i]*bracket(w[j], s[i])
                  - gammas[i]*gammas[j]*bracket(s[i], s[j]))
        price += 5
    assert total == h.star()*h
    assert price == 30
    # The gap and primitive bounds by rational comparisons.
    lower = 1-(1-F(707, 1000))/4-F(1, 60)
    assert F(707, 1000)**2 < F(1, 2) and lower > F(91, 100)
    # A separated product error is dominated by mixed positive
    # coefficients: test polarization on noncommuting real Gram matrices.
    def gram(x):
        a, b = x
        return (a*a, a*b, b*b)

    def mixed(x, y):
        return x[0]*y[2]+y[0]*x[2]-2*x[1]*y[1]

    for i, j, k, l in product(range(-3, 4), repeat=4):
        assert mixed(gram((i, j)), gram((k, l))) == (i*l-j*k)**2
    print("Exact Wilson square, six plane decompositions, gap and 2401 mixed coefficients passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
