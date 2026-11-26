"""Exact full-word, clover, and covariant-difference certificate.

Author: GPT-6 Astra Pro, compact agent. Operator: Li Botao.
24 November 2026, Pacific date. Parent Issue 72.
"""
from itertools import combinations
from fractions import Fraction
from pathlib import Path
import importlib.util
import json

source = Path(__file__).with_name("verify_three_curvature_words.py")
spec = importlib.util.spec_from_file_location("exact_words", source)
w = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w)
PLANES = list(combinations(range(4), 2))


def vector_sum(items):
    result = w.ZERO
    for item in items:
        result = w.add(result, item)
    return result


def conjugate(path_matrix, matrix):
    return w.product([path_matrix, matrix, w.inv(path_matrix)])


def plaquette_path(plane):
    i, j = plane
    return [i + 1, j + 1, -i - 1, -j - 1]


def curvature(x, plane):
    matrix = w.transport(plaquette_path(plane), x)[0]
    return w.scale(w.add(matrix, w.scale(w.inv(matrix), -1)), Fraction(1, 2))


def path_difference(path, start, plane):
    position = start
    prefix = w.ONE
    result = w.ZERO
    for step in path:
        following = w.move(position, step)
        edge = w.edge(position, step)
        difference = w.add(conjugate(edge, curvature(following, plane)),
                           w.scale(curvature(position, plane), -1))
        if step < 0:
            forward = w.edge(following, -step)
            positive = w.add(conjugate(forward, curvature(position, plane)),
                             w.scale(curvature(following, plane), -1))
            assert difference == w.scale(conjugate(w.inv(forward), positive), -1)
        result = w.add(result, conjugate(prefix, difference))
        prefix = w.mul(prefix, edge)
        position = following
    assert result == w.add(conjugate(prefix, curvature(position, plane)),
                            w.scale(curvature(start, plane), -1))
    return result


def clover(x, plane):
    i, j = plane
    mu, nu = i + 1, j + 1
    actual = [[mu, nu, -mu, -nu], [nu, -mu, -nu, mu],
              [-mu, -nu, mu, nu], [-nu, mu, nu, -mu]]
    paths = [[], [-mu], [-mu, -nu], [-nu]]
    based = []
    differences = []
    for loop, path in zip(actual, paths):
        matrix = w.transport(loop, x)[0]
        antihermitian = w.scale(
            w.add(matrix, w.scale(w.inv(matrix), -1)), Fraction(1, 2)
        )
        transport, y = w.transport(path, x)
        assert antihermitian == conjugate(transport, curvature(y, plane))
        based.append(antihermitian)
        differences.append(path_difference(path, x, plane))
    result = w.scale(vector_sum(based), Fraction(1, 4))
    exact_difference = w.scale(vector_sum(differences), Fraction(1, 4))
    assert exact_difference == w.add(result, w.scale(curvature(x, plane), -1))
    return result, exact_difference


def filling(word, root):
    current = list(word)
    data = []
    while True:
        swap = next((i for i in range(len(current) - 1)
                     if abs(current[i]) > abs(current[i + 1])), None)
        if swap is None:
            break
        a, b = current[swap:swap + 2]
        prefix_path = current[:swap]
        prefix, position = w.transport(prefix_path, root)
        i, j = sorted((abs(a) - 1, abs(b) - 1))
        plane = (i, j)
        lower = list(position)
        for step in (a, b):
            if step < 0:
                lower[abs(step) - 1] -= 1
        lower = tuple(lower)
        extra = []
        for axis in (i, j):
            if lower[axis] < position[axis]:
                extra.append(-axis - 1)
        side, reached = w.transport(extra, position)
        assert reached == lower
        sign = (1 if abs(a) < abs(b) else -1) * (1 if a > 0 else -1) * (
            1 if b > 0 else -1
        )
        positive = w.transport(plaquette_path(plane), lower)[0]
        actual = w.transport([a, b, -a, -b], position)[0]
        assert actual == conjugate(side, positive if sign > 0 else w.inv(positive))
        complete_path = prefix_path + extra
        matrix = conjugate(w.mul(prefix, side),
                           positive if sign > 0 else w.inv(positive))
        data.append((matrix, plane, sign, complete_path, lower))
        current[swap:swap + 2] = [b, a]
    assert w.transport(current, root)[0] == w.ONE
    assert w.product([item[0] for item in data]) == w.transport(word, root)[0]
    return data


def check(word, root):
    original, endpoint = w.transport(word, root)
    assert endpoint == root
    data = filling(word, root)
    factors = [item[0] for item in data]
    chords = [w.add(u, w.scale(w.ONE, -1)) for u in factors]
    radial = [u[0] - 1 for u in factors]
    remainder = sum(r * r for r in radial) / 2
    remainder -= sum(radial[i] * radial[j] for i, j in combinations(range(len(data)), 2))
    remainder -= sum(w.product([chords[i], chords[j], chords[k],
                                *factors[k + 1:]])[0]
                     for i, j, k in combinations(range(len(data)), 3))
    transported, at_root, differences, clovers, clover_differences = [], [], [], [], []
    areas = {plane: 0 for plane in PLANES}
    for _, plane, sign, path, y in data:
        transport = w.transport(path, root)[0]
        transported.append(w.scale(conjugate(transport, curvature(y, plane)), sign))
        at_root.append(w.scale(curvature(root, plane), sign))
        differences.append(w.scale(path_difference(path, root, plane), sign))
        clover_value, delta = clover(root, plane)
        clovers.append(w.scale(clover_value, sign))
        clover_differences.append(w.scale(delta, -sign))
        areas[plane] += sign
        assert len(path) <= len(word) + 2

    derivative_remainder = Fraction(0)
    for i in range(len(data)):
        for j in range(len(data)):
            derivative_remainder -= (
                w.mul(differences[i], transported[j])[0]
                + w.mul(at_root[i], differences[j])[0]
                + w.mul(clover_differences[i], at_root[j])[0]
                + w.mul(clovers[i], clover_differences[j])[0]
            ) / 2
    clover_total = vector_sum(clovers)
    quadratic = -w.mul(clover_total, clover_total)[0] / 2
    assert 1 - original[0] == quadratic + remainder + derivative_remainder

    polygon_areas = {plane: 0 for plane in PLANES}
    point = root
    for step in word:
        following = w.move(point, step)
        for i, j in PLANES:
            polygon_areas[(i, j)] += (point[i] - root[i]) * (following[j] - point[j])
        point = following
    assert polygon_areas == areas

    local_curvatures = {plane: clover(root, plane)[0] for plane in PLANES}
    coefficients = []
    expanded_quadratic = Fraction(0)
    for i, alpha in enumerate(PLANES):
        for beta in PLANES[i:]:
            coefficient = -Fraction(areas[alpha] * areas[beta], 4 if alpha == beta else 2)
            coefficients.append(str(coefficient))
            expanded_quadratic += coefficient * 2 * w.mul(
                local_curvatures[alpha], local_curvatures[beta]
            )[0]
    assert expanded_quadratic == quadratic
    return {"length": len(word), "filling_faces": len(data),
            "areas": [areas[p] for p in PLANES],
            "all_21_clover_coefficients": coefficients,
            "nonlinear_remainder": str(remainder + derivative_remainder)}


def main():
    cases = [plaquette_path(plane) for plane in PLANES]
    cases += [plaquette_path(a) + plaquette_path(b) for a, b in combinations(PLANES, 2)]
    cases += [[-2, 4, 2, -4], [4, 2, -1, -3, -4, -2, 1, 3],
              [1, 2, -3, 4, -1, -2, 3, -4]]
    checks = [check(word, (0, -1, 1, 0)) for word in cases]
    certificate = {
        "author": "GPT-6 Astra Pro, compact agent",
        "operator": "Li Botao",
        "date": "2026-11-24 Pacific",
        "parent_issue": 72,
        "arithmetic": "exact rational Hamilton quaternions and integer polygon areas",
        "full_noncommuting_word_checks": len(checks),
        "all_21_pairs_separately_represented": True,
        "checks": checks,
        "scope": (
            "Exact finite full-word, clover and covariant-difference identities. "
            "No nonlinear mean, global variational reference, or C15 closure "
            "is inferred from this certificate."
        ),
    }
    destination = Path(__file__).with_name("full_word_factorization_certificate.json")
    destination.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps({"passed": True, "complete_words": len(checks),
                      "clover_pairs": 21}, indent=2))


if __name__ == "__main__":
    main()
