"""Exact four-axis transport follows coordinatewise from the endpoint calculation."""
import json
from itertools import product


def distance(n, x, y):
    return min((x-y) % n, (y-x) % n)


def cases(n, l):
    # Translate one parent to zero and take each cyclic displacement, both
    # extremal and interior offsets. Include independently shifted lifts.
    assert n % 32 == 0 and l % 2
    count = edge = 0
    c = (l-1)//2
    for k in range(n):
        d = distance(n, 0, k)
        largest = 0
        for u,v in product(range(-c,c+1), repeat=2):
            x, y = u - n*l, k*l + v + 2*n*l
            dx = distance(l*n, x, y)
            dp = distance(n, (x+c)//l, (y+c)//l)
            assert d == dp and dx <= l*d+l-1
            assert d >= n//32 or dx < l*n//32
            count += 1
            largest = max(largest,dx)
            if dx == l*n//32 and d == n//32:
                edge += 1
        if d == n//32-1:
            assert largest == l*n//32-1
    assert edge == 2*l
    return count


def history(n, factors):
    # At depth m test the nearest bad displacement at the most
    # unfavorable permitted offsets along the whole composed tree.
    length = 1
    for l in factors:
        length *= l
    side = n*length
    out = []
    for x in (0, -(length//2), length//2, -1, side-1):
        for d in (side//32-1,side//32,side//32+1,side//2):
            a,b = x,x+d
            step_side = side
            prev = d
            for l in factors:
                a,b = (a+l//2)//l, (b+l//2)//l
                step_side //= l
                new = distance(step_side,a,b)
                assert new >= prev//l
                if d >= side//32:
                    assert new >= step_side//32
                prev = new
            assert a == (x+length//2)//length
            assert b == (x+d+length//2)//length
            out.append(new)
    return out


def selector():
    # Transparent rational witness for why a quotient by the activation
    # mask is invalid and both copies of the cover response are needed.
    from fractions import Fraction as Q
    checks = alters = 0
    for root, old, common, enlarged in product([0,1],repeat=4):
        if common>old or enlarged>old:
            continue
        d,q = Q(1,3), Q(-5,11)
        unit,resp = Q(13,7), Q(9,5)
        price = unit if old else Q(2,7)
        good = old*unit
        reg = d*common*(resp-unit) + q*enlarged*unit
        err = d*((root-common)*resp+common*unit-good+good-price)
        err += q*(good-enlarged*unit+price-good)
        want = d*root*resp+(q-d)*price
        assert reg+err == want
        alters += reg+err-d*(root-common)*resp != want
        checks += 1
    assert alters
    return checks, alters


def main():
    cases_all = sum(cases(n,l) for n in [32,96,288] for l in [3,9,27])
    depth12 = history(96,[3,9,27]*4)
    assert min(depth12) == 2 and max(depth12)==48
    print(json.dumps(dict(pairs=cases_all,depth12=depth12,
                         placement=selector()), sort_keys=True,separators=(",",":")))


if __name__ == "__main__":
    main()
