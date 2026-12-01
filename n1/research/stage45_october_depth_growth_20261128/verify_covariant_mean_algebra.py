"""Exact rational checks for the twisted operator and positive curl algebra."""

from fractions import Fraction as F
from itertools import combinations, product


ROTATION = ((F(3,5), F(-4,5)), (F(4,5), F(3,5)))
PERIOD = 5


def add(u,v):
    return tuple(a+b for a,b in zip(u,v))


def scale(a,v):
    return tuple(a*x for x in v)


def rotate(v, winding):
    if not winding:
        return v
    sign = 1 if winding > 0 else -1
    x,y = v
    once = (ROTATION[0][0]*x-sign*ROTATION[1][0]*y,
            sign*ROTATION[1][0]*x+ROTATION[1][1]*y)
    return rotate(once,winding-sign)


def periodized_apply(kernel, values):
    out = []
    for x in range(PERIOD):
        value = (F(0), F(0))
        for displacement, weight in kernel.items():
            winding,y = divmod(x+displacement, PERIOD)
            value = add(value,scale(weight,rotate(values[y],winding)))
        out.append(value)
    return out


def convolution(k,l):
    out = {}
    for (x,a),(y,b) in product(k.items(),l.items()):
        out[x+y] = out.get(x+y,F(0))+a*b
    return out


def curl_identity():
    checked = 0
    for k in range(1,50):
        d = [F((k+i*i) % (i+5)-2,i+1) for i in range(4)]
        a = [F((k*i+i+1) % 11-5,i+2) for i in range(4)]
        w = [F(k+i+2,2*i+1) for i in range(4)]
        den = sum(wi*di*di for wi,di in zip(w,d))
        if not den:
            continue
        projected = sum(wi*ai*ai for wi,ai in zip(w,a))
        projected -= sum(wi*di*ai for wi,di,ai in zip(w,d,a))**2 / den
        curl = sum(w[i]*w[j]*(d[i]*a[j]-d[j]*a[i])**2
                   for i,j in combinations(range(4),2)) / den
        assert curl == projected >= 0
        checked += 1
    return checked


def main():
    kernel = {-12:F(2,7), -3:F(-1,6), 0:F(7,8), 7:F(1,5)}
    partner = {-7:F(1,4), 1:F(-3,8), 8:F(2,9)}
    for index in range(2*PERIOD):
        field = [tuple(F(2*y+c == index) for c in range(2))
                 for y in range(PERIOD)]
        lhs = periodized_apply(kernel,periodized_apply(partner,field))
        rhs = periodized_apply(convolution(kernel,partner),field)
        assert lhs == rhs
        assert periodized_apply({PERIOD:F(1)},field) != field
    print("Twisted operator composition agrees on all 10 rational basis modes.")
    print(f"Weighted curl and quotient precision agree in {curl_identity()} exact cases.")


if __name__ == "__main__":
    main()
