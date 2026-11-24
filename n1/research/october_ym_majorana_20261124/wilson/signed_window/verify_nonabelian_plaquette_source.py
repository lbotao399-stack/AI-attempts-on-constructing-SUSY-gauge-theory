"""Check the rooted Haar substitution on the binary tetrahedral SU(2) subgroup."""
from itertools import product


def quaternion_product(q, v):
    a, b, c, d = q
    w, x, y, z = v
    doubled = (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y,
               a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w)
    assert all(t % 2 == 0 for t in doubled)
    return tuple(t // 2 for t in doubled)


# The stored integer components are twice the quaternion coordinates.
units = [tuple(s if i == j else 0 for i in range(4))
         for j in range(4) for s in (2, -2)]
elements = units + list(product((-1, 1), repeat=4))
identity = elements.index((2, 0, 0, 0))
mul = [[elements.index(quaternion_product(q, v)) for v in elements]
       for q in elements]
inv = [row.index(identity) for row in mul]


def tree_frame(links):
    # Root 0, edges 1->0, 1->2, 2->0. The first tree edge is reversed.
    at_one = inv[links[0]]
    return (identity, at_one, mul[at_one][links[1]])


def based_sources(frames, sources):
    return tuple(mul[mul[inv[frames[base]]][b]][frames[base]]
                 for base, b in zip((1, 1, 2), sources))


def transform(links, sources):
    return tuple(mul[d][u] for d, u in zip(based_sources(tree_frame(links), sources), links))


def relative(gauge, hopping):
    # The relative source uses the inverse frames of the prescribed gauge source.
    difference = tuple(mul[c][inv[b]] for b, c in zip(gauge, hopping))
    return based_sources(tuple(inv[h] for h in tree_frame(gauge)), difference)


def loop_trace(links):
    return elements[mul[mul[inv[links[0]]][links[1]]][links[2]]][0]


def main():
    gauge = (9, 2, 19)
    hopping = (4, 16, 11)
    dressed = relative(gauge, hopping)
    inverse_source = relative(gauge, (identity,) * 3)
    seen = set()
    sums = [0, 0]
    for links in product(range(24), repeat=3):
        changed = transform(links, gauge)
        seen.add(changed)
        assert transform(changed, inverse_source) == links
        assert transform(changed, dressed) == transform(links, hopping)
        assert tree_frame(changed) == tuple(
            mul[b][h] for b, h in zip(tree_frame(gauge), tree_frame(links))
        )
        # Fundamental and adjoint characters of the same triangle.
        sums[0] += (3 + loop_trace(changed)) * (loop_trace(transform(links, hopping))**2 - 1)
        sums[1] += (3 + loop_trace(links)) * (loop_trace(transform(links, dressed))**2 - 1)
    assert len(seen) == 24**3
    assert sums[0] == sums[1]
    assert dressed != tuple(mul[c][inv[b]] for b, c in zip(gauge, hopping))
    print(f"{len(seen)} Haar configurations; inverse, ordered relative source, frames and weight sums agree")


if __name__ == "__main__":
    main()
