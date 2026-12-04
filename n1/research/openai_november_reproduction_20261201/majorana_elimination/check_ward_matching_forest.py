"""Rational four-dimensional angular comparison for six matchings and a forest."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import prod


# A positive bond is labeled by its coordinate direction and its base-site parity.
ORDER = ((0, 0), (1, 0), (2, 1), (3, 1), (2, 0), (3, 0))
FOREST = ((0, 1), (1, 1))
ARMS = (
    (86, 97, 96, 96, 96, 96),
    (81, 225, 107, 107, 107, 107),
    (252, 91, 252, 91, 120, 120),
    (290, 105, 290, 105, 117, 286),
    (112, 309, 112, 309, 306, 125),
    (131, 362, 131, 362, 313, 313),
)
EXPECTED = (F(4080726625357, 898915000000), F(94972602171, 22472875000),
            F(342394602461, 89326875000), F(2387082665929, 714615000000),
            F(16842779137, 5865000000), F(1691608901, 733125000))


def move(site, axis, step):
    dest = list(site)
    dest[axis] += step
    return tuple(dest)


def radial_cost(step):
    mu, parity = ORDER[step]
    light = F(9, 10)

    def future(axis, base):
        if (axis, base) in FOREST:
            return F(11, 10)
        return light if (axis, base) in ORDER[step+1:] else F(0)

    opposite = future(mu, 1-parity)
    outer = (5+8*light)/(6+8*light)
    price = 4+outer+8*opposite
    near = [F(n, 1000) for n in ARMS[step]]
    far = [near[i ^ 1] for i in range(6)]
    collinear = sum(near)/(6+8*opposite)
    result = price/(1+price)*sum((1-a-b)**2 for a,b in zip(near,far))
    sides = [(axis,sign) for axis in range(4) if axis != mu for sign in (-1,1)]
    for end,arms in enumerate((near,far)):
        result += 8*opposite*collinear**2
        for i,((axis,sign),a) in enumerate(zip(sides,arms)):
            base = (parity+end+(sign < 0)) % 2
            result += (a-collinear)**2+8*future(axis,base)*a*a
            result += sum((a-arms[j])**2 for j in range(i) if sides[j][0] != axis)

    # Independently enumerate *every* Wilson face touching a moving bond.
    # At identity its four-times Hessian loss equals its squared oriented curl.
    start = (parity,0,0,0)
    end = move(start,mu,1)
    velocity = {(start,mu): F(1), (move(start,mu,-1),mu): -collinear,
                (end,mu): -collinear}
    second_helpers = set()
    for (axis,sign),a,b in zip(sides,near,far):
        velocity[start if sign == 1 else move(start,axis,-1),axis] = sign*a
        velocity[end if sign == 1 else move(end,axis,-1),axis] = -sign*b
        first = (1-a-b)/(1+price)
        velocity[move(start,axis,sign),mu] = first
        key = (move(start,axis,2*sign),mu)
        velocity[key] = first/(6+8*light)
        second_helpers.add(key)
    faces = {(base,min(axis,j),max(axis,j))
             for site,axis in velocity for j in range(4) if j != axis
             for base in (site,move(site,j,-1))}
    curl_cost = F(0)
    for site,i,j in faces:
        curl = (velocity.get((site,i),0)+velocity.get((move(site,i,1),j),0)
                -velocity.get((move(site,j,1),i),0)-velocity.get((site,j),0))
        curl_cost += curl**2
    for (site,axis),speed in velocity.items():
        if (site,axis) != (start,mu):
            tilt = light if (site,axis) in second_helpers else future(axis,sum(site)%2)
            curl_cost += 8*tilt*speed**2
    assert curl_cost == result
    return result


def walk_sum(parity):
    """Squared norms of j-step rows give the diagonal of the 2j-step walk."""
    state = {(parity,0,0,0): 1}
    result = F(0)
    for j in range(1,13):
        nxt = defaultdict(int)
        for site,count in state.items():
            for axis in range(4):
                for sign in (-1,1):
                    bond = axis,(sum(site)+(sign < 0)) % 2
                    nxt[move(site,axis,sign)] += count*(11 if bond in FOREST else 9)
        state = nxt
        assert sum(state.values()) == 76**j
        result += F(sum(count**2 for count in state.values()),2*j*76**(2*j))
    return result


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    costs = tuple(radial_cost(j) for j in range(6))
    assert costs == EXPECTED
    returns = walk_sum(0)
    assert walk_sum(1) == returns
    ratio = F(11,76)**2*prod(1+8*F(9,10)/c for c in costs)
    z = (ratio-1)/(ratio+1)
    assert 0 < z < 1
    # One half logarithm: truncate its strictly positive atanh series.
    margin = sum(z**(2*j+1)/(2*j+1) for j in range(80)) + returns - F(19,10)*F(41,50)
    assert F(16,100000) < margin < F(17,100000)
    print('6 complete star costs, 24 even-walk returns, strict margin > 16/100000; u = 41/50')
