"""Check the common center action on all temporal clocks, face types, and seam wraps."""

from itertools import product


def blocks(n):
    q, remainder = divmod(n, 4)
    if remainder == 2:
        lengths = [q-1, q+1, q+1, q+1]
    else:
        lengths = [q+int(i < remainder) for i in range(4)]
    assert sum(lengths) == n and max(lengths) <= n//3-3
    return [i for i, length in enumerate(lengths) for _ in range(length)]


def geometry(n):
    tag = blocks(n)
    partial = [0]
    for block in tag:
        partial.append(partial[-1] ^ block)
    if n % 2 == 0:
        assert partial[-1] == 0

    # On an odd cycle these representatives realize every possible
    # (site color, forward-neighbor color) pair, including the wrap.
    representatives = [0, 1, 2, n-1]
    def link(x, axis):
        time = x[0]
        if axis == 0:
            return 0
        if n % 2 == 0:
            parity = sum(x[1:axis]) % 2
            return partial[time] ^ (tag[time] if parity else 0)
        color = 0
        for coordinate in x[:axis]:
            color ^= coordinate % 3
        return (0, color, color << 2, color ^ (color << 2))[tag[time]]

    def step(x, axis):
        return tuple((v+1) % n if j == axis else v for j, v in enumerate(x))

    # faces[clock] contains every tag occurring on a leaf based at this clock.
    faces = [set() for _ in range(n)]
    for time in range(n):
        for space in product(representatives, repeat=3):
            x = (time, *space)
            for i in range(4):
                for j in range(i+1, 4):
                    value = link(x,i) ^ link(step(x,i),j) ^ link(step(x,j),i) ^ link(x,j)
                    faces[time].add(value)
                    if i == 0:
                        faces[(time+1) % n].add(value)
                    if n % 2 == 0:
                        assert value in (tag[time], tag[(time+int(i == 0)) % n])
    for mask in range(1, 4 if n % 2 == 0 else 16):
        if n % 2 == 0:
            lower = 6 * sum((mask & v).bit_count() % 2 for v in tag)
            assert 7*lower >= 20*n
        else:
            active = [slot for slot, dual_tag in enumerate((0, mask & 3, mask >> 2,
                                                            (mask & 3) ^ (mask >> 2))) if dual_tag]
            lower = sum(4*tag.count(slot)-4 for slot in active)
        assert 5*lower >= 8*n
    differences = {a ^ b for clock in range(n) for shift in (-1,0,1)
                   for a in faces[clock] for b in faces[(clock+n//3+shift) % n]}
    assert 0 not in differences
    masks = range(16 if n % 2 else 4)
    for char in differences:
        assert sum((-1)**((mask & char).bit_count()) for mask in masks) == 0
    if n % 2 == 0:
        assert differences == {1,2,3}
        # The orbit conditional numerator is computed exactly by its three characters.
        for row in ((1,2,-4),(-3,0,5)):
            chars = [[(-1)**((mask & k).bit_count()) for k in (1,2,3)] for mask in masks]
            values = [sum(u*v for u,v in zip(row, signs)) for signs in chars]
            weights = [2,3,7,11]
            direct = sum(x*y for x,y in zip(values,weights))
            projected = sum(v*sum(w*c[i] for w,c in zip(weights,chars)) for i,v in enumerate(row))
            assert direct == projected and sum(values) == 0
    print(n, len(masks), "masks,", len(differences), "distinct nontrivial leaf-pair characters")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    # Every nonempty odd subset of nonzero 3-bit tags with zero XOR contains a line.
    from functools import reduce
    from itertools import combinations
    from operator import xor
    lines = {frozenset((i,j,i^j)) for i,j in combinations(range(1,8),2)}
    assert len(lines) == 7 and all(left & right for left in lines for right in lines)
    for size in (1,3,5,7):
        for subset in combinations(range(1,8),size):
            if reduce(xor, subset) == 0:
                assert any(line.issubset(subset) for line in lines)
    from fractions import Fraction
    a = Fraction(1, 2592)
    b = 4-a
    exponent = 6*(3/(4*b**2) + 45/(32*b**4*(1-3/b)))
    exp_upper = (1-exponent/128)**(-128)
    ratio_no_root = (((4+a)**2+4)/b**2)**3 * exp_upper * ((1+a)/(1-a))**6 / 36**2
    assert (ratio_no_root**10) * 3**45 < Fraction(1,2**16)
    assert (2*2304/a)**2 < 2**48
    print("Signed tail factor to the tenth power < 2^-16.")
    for period in (36,39,42,45,48,51,54,57,60):
        geometry(period)
