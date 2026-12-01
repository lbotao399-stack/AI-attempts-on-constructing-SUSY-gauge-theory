"""Exact integer Laurent checks for the two-sided curl-kernel obstruction."""

from itertools import combinations
from random import Random

DIM = 4
ZERO = (0,) * DIM


def add(out, key, coefficient):
    out[key] = out.get(key, 0) + coefficient
    if not out[key]:
        del out[key]


def plus(*xs):
    out = {}
    for x in xs:
        for key, coefficient in x.items():
            add(out, key, coefficient)
    return out


def scale(x, factor):
    return {key: factor * coefficient for key, coefficient in x.items()
            if factor * coefficient}


def bit_indices(mask):
    return tuple(i for i in range(DIM) if mask >> i & 1)


def move_power(power, i, value):
    return power[:i] + (value,) + power[i + 1:]


def change_mask(left, right, side, new):
    return (new, right) if side == 0 else (left, new)


def contraction(x, side):
    out = {}
    for (power, left, right), coefficient in x.items():
        active = (left, right)[side]
        for position, i in enumerate(bit_indices(active)):
            sign = (-1) ** position
            reduced = change_mask(left, right, side, active ^ (1 << i))
            add(out, (move_power(power, i, power[i] + 1), *reduced),
                sign * coefficient)
            add(out, (power, *reduced), -sign * coefficient)
    return out


def projector(x, side, i):
    out = {}
    for (power, left, right), coefficient in x.items():
        if not ((left, right)[side] >> i & 1):
            add(out, (move_power(power, i, 0), left, right), coefficient)
    return out


def local_homotopy(x, side, i):
    out = {}
    for (power,left,right), coefficient in x.items():
        active = (left,right)[side]
        if active >> i & 1:
            continue
        sign = (-1) ** ((active & ((1 << i)-1)).bit_count())
        raised = change_mask(left,right,side,active | (1 << i))
        exponent = power[i]
        for shift in range(min(0,exponent), max(0,exponent)):
            add(out, (move_power(power,i,shift), *raised),
                sign * coefficient * (1 if exponent > 0 else -1))
    return out


def homotopy(x, side):
    out = {}
    for i in range(DIM):
        part = local_homotopy(x,side,i)
        for j in range(i):
            part = projector(part,side,j)
        out = plus(out,part)
    return out


def evaluate(x):
    out = {}
    for (_,left,right), coefficient in x.items():
        add(out,(ZERO,left,right),coefficient)
    return out


def reflection(x, axis):
    out = {}
    for (power,left,right), coefficient in x.items():
        count = (left >> axis & 1) + (right >> axis & 1)
        exponent = move_power(power, axis, -power[axis] - count)
        add(out, (exponent,left,right), (-1)**count * coefficient)
    return out


def shuffle(left_degree):
    out = {}
    for left in combinations(range(DIM),left_degree):
        right = tuple(i for i in range(DIM) if i not in left)
        swaps = sum(i > j for i in left for j in right)
        key = ZERO, sum(1 << i for i in left), sum(1 << j for j in right)
        add(out,key,(-1)**swaps)
    return out


def lifts(k):
    a = homotopy(contraction(k,1),0)
    b = homotopy(contraction(a,1),0)
    assert contraction(a,0) == contraction(k,1)
    assert contraction(b,0) == contraction(a,1)
    return a,b


def random_tensor(p,q,rng):
    out = {}
    for _ in range(35):
        powers = tuple(rng.randrange(-3,4) for _ in range(DIM))
        left = sum(1 << i for i in rng.sample(range(DIM),p))
        right = sum(1 << i for i in rng.sample(range(DIM),q))
        add(out,(powers,left,right),rng.randrange(-7,8))
    return out


def main():
    rng = Random(20261128)
    omega = {(ZERO,15,0):1}
    assert evaluate(lifts(shuffle(2))[1]) == scale(omega,-1)
    for trial in range(30):
        d = random_tensor(3,2,rng)
        e = random_tensor(2,3,rng)
        k = plus(contraction(d,0),contraction(e,1),
                 scale(shuffle(2),trial-13))
        assert not contraction(contraction(k,1),0)
        assert evaluate(lifts(k)[1]) == scale(omega,13-trial)
        for axis in range(DIM):
            for side in range(2):
                assert reflection(contraction(d,side),axis) == contraction(
                    reflection(d,axis),side
                )
        invariant = plus(k,reflection(k,trial % DIM))
        a,b = lifts(invariant)
        assert not evaluate(b)
        c = homotopy(b,1)
        assert contraction(c,1) == b
        d = homotopy(plus(a,scale(contraction(c,0),-1)),1)
        e = homotopy(plus(invariant,scale(contraction(d,0),-1)),1)
        assert plus(contraction(d,0),contraction(e,1)) == invariant
    print("Verified 30 exact Laurent null kernels, orientation signs and even lifts.")


if __name__ == "__main__":
    main()
