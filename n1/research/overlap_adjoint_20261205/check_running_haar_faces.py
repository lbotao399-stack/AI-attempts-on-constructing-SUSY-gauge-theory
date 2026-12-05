"""Prescribe and reconstruct the selected elementary faces in a noncommuting SU(2) subgroup."""
from itertools import product
from random import Random


# Signed labels 1,i,j,k for the unit quaternions Q8 in SU(2).
PRODUCT = (
    (1, 2, 3, 4),
    (2, -1, 4, -3),
    (3, -4, -1, 2),
    (4, 3, -2, -1),
)


def multiply(*factors):
    result = 1
    for element in factors:
        sign = 1 if result * element > 0 else -1
        result = sign * PRODUCT[abs(result) - 1][abs(element) - 1]
    return result


def inverse(element):
    return element if abs(element) == 1 else -element


def step(site, axis, period):
    new = list(site)
    new[axis] = (new[axis] + 1) % period
    return tuple(new)


def build(dimension, period, rng):
    last_axis = dimension - 1
    base = list(product(range(period), repeat=last_axis))
    links = {}
    faces = {}
    if last_axis:
        base_links, base_faces = build(last_axis, period, rng)
        for (site, axis), value in base_links.items():
            links[site + (0,), axis] = value
        for (site, axis, other), value in base_faces.items():
            faces[site + (0,), axis, other] = value
    elements = (-4, -3, -2, -1, 1, 2, 3, 4)
    for time in range(period - 1):
        for site in base:
            current = site + (time,)
            links[current, last_axis] = 1
            for axis in range(last_axis):
                target = rng.choice(elements)
                faces[current, last_axis, axis] = target
                links[site + (time + 1,), axis] = multiply(target, links[current, axis])

    for site in base:  # Lexicographic order places each tree parent first.
        wrapping = site + (period - 1,)
        if not any(site):
            links[wrapping, last_axis] = rng.choice(elements)
            continue
        axis = max(index for index, coordinate in enumerate(site) if coordinate)
        parent = list(site)
        parent[axis] -= 1
        parent = tuple(parent)
        base_parent = parent + (0,)
        wrap_parent = parent + (period - 1,)
        target = rng.choice(elements)
        faces[wrap_parent, last_axis, axis] = target
        links[wrapping, last_axis] = multiply(
            inverse(links[wrap_parent, axis]), inverse(target),
            links[wrap_parent, last_axis], links[base_parent, axis],
        )
    return links, faces


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert multiply(2, 3) != multiply(3, 2)
    rng = Random(305)
    checked = 0
    for dimension in (2, 3, 4):
        for period in (2, 3, 4, 5):
            for _ in range(3):
                links, faces = build(dimension, period, rng)
                assert len(links) == dimension * period**dimension
                assert len(faces) == (dimension - 1) * (period**dimension - 1)
                for (site, axis, other), target in faces.items():
                    observed = multiply(
                        links[site, axis], links[step(site, axis, period), other],
                        inverse(links[step(site, other, period), axis]),
                        inverse(links[site, other]),
                    )
                    assert observed == target
                checked += len(faces)
    print(f"{checked} prescribed noncommuting plaquette products reconstructed in 36 finite boxes.")


if __name__ == "__main__":
    main()
