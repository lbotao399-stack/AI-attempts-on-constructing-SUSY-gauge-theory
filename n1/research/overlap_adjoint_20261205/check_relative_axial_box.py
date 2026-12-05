#!/usr/bin/env python3
"""Exact rational noncommuting checks for the boundary-fixed axial gauge.

These finite fixtures supplement relative_axial_box_source_bound.md.
They do not prove any interacting continuum or source-integrability claim.
"""

from fractions import Fraction
from itertools import product
import argparse
import json
from pathlib import Path


ONE = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))


def multiply(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (a * e - b * f - c * g - d * h,
            a * f + b * e + c * h - d * g,
            a * g - b * h + c * e + d * f,
            a * h + b * g - c * f + d * e)


def inverse(q):
    return (q[0], -q[1], -q[2], -q[3])


def power(q, n):
    if n < 0:
        return power(inverse(q), -n)
    answer = ONE
    while n:
        if n % 2:
            answer = multiply(answer, q)
        q = multiply(q, q)
        n //= 2
    return answer


def cayley(axis, parameter):
    denominator = 1 + parameter * parameter
    answer = [(1 - parameter * parameter) / denominator,
              Fraction(0), Fraction(0), Fraction(0)]
    answer[axis + 1] = 2 * parameter / denominator
    return tuple(answer)


def shift(vertex, direction):
    answer = list(vertex)
    answer[direction] += 1
    return tuple(answer)


def conjugate(p, q):
    return multiply(multiply(p, q), inverse(p))


def chord_squared(p, q=ONE):
    return 2 - 2 * sum(a * b for a, b in zip(p, q))


def boundary_vertex(vertex, width):
    return any(coordinate in (0, width) for coordinate in vertex)


def boundary_edge(vertex, direction, width):
    return any(vertex[i] in (0, width) for i in range(4) if i != direction)


def gauge_transform(field, gauges):
    return {(vertex, direction): multiply(
        multiply(gauges[vertex], value), inverse(gauges[shift(vertex, direction)]))
        for (vertex, direction), value in field.items()}


def plaquette(field, vertex, first, second):
    return multiply(multiply(multiply(field[vertex, first],
        field[shift(vertex, first), second]),
        inverse(field[shift(vertex, second), first])),
        inverse(field[vertex, second]))


def run(width, curved_reference=False):
    vertices = list(product(range(width + 1), repeat=4))
    edges = [(vertex, direction) for vertex in vertices
             for direction in range(4) if vertex[direction] < width]
    columns = list(product(range(width + 1), repeat=3))
    small = Fraction(1, 100000)
    roots = {a: (ONE if any(x in (0, width) for x in a)
                  else cayley(sum(a) % 3, small)) for a in columns}
    base_reference = {
        (vertex, direction): (
            cayley((direction + sum(vertex)) % 3,
                   small * Fraction(1 if vertex[0] % 2 else -1, 2))
            if curved_reference and direction != 0 else ONE)
        for vertex, direction in edges}
    raw = {}
    for vertex, direction in edges:
        if boundary_edge(vertex, direction, width):
            raw[vertex, direction] = base_reference[vertex, direction]
        elif direction == 0:
            exponent = 2 if vertex[0] == 0 else 0 if vertex[0] == 1 else 1
            raw[vertex, direction] = power(roots[vertex[1:]], exponent)
        else:
            raw[vertex, direction] = multiply(base_reference[vertex, direction],
                cayley((direction + sum(vertex)) % 3,
                       small * (1 if sum(vertex) % 2 else -1)))

    # This common, non-small frame preserves the chosen reference curvature.
    frame_generators = [cayley(0, Fraction(1, 2)), cayley(1, Fraction(1, 3)),
                        cayley(2, Fraction(1, 4)), cayley(0, Fraction(1, 5))]
    frame = {}
    for vertex in vertices:
        value = ONE
        for coordinate, generator in zip(vertex, frame_generators):
            value = multiply(value, power(generator, coordinate))
        frame[vertex] = value
    reference = gauge_transform(base_reference, frame)
    outgoing = gauge_transform(raw, frame)
    for edge in edges:
        if boundary_edge(*edge, width):
            assert outgoing[edge] == reference[edge]

    reference_transport = {}
    outgoing_transport = {}
    gauges = {}
    for a in columns:
        reference_transport[0, a] = ONE
        outgoing_transport[0, a] = ONE
        for height in range(width):
            vertex = (height,) + a
            reference_transport[height + 1, a] = multiply(
                reference_transport[height, a], reference[vertex, 0])
            outgoing_transport[height + 1, a] = multiply(
                outgoing_transport[height, a], outgoing[vertex, 0])
        discrepancy = multiply(outgoing_transport[width, a],
                               inverse(reference_transport[width, a]))
        root_in_bottom_frame = conjugate(frame[(0,) + a], roots[a])
        assert discrepancy == power(root_in_bottom_frame, width)
        # The exact width-th root is on the principal arc: its angle is
        # 2*atan(1/100000), and width<=4, hence below 1/2 in absolute value.
        for height in range(width + 1):
            vertex = (height,) + a
            gauges[vertex] = multiply(multiply(
                inverse(reference_transport[height, a]),
                power(root_in_bottom_frame, -height)),
                outgoing_transport[height, a])
            assert sum(value * value for value in gauges[vertex]) == 1
            if boundary_vertex(vertex, width):
                assert gauges[vertex] == ONE

    changed = gauge_transform(outgoing, gauges)
    energy = Fraction(0)
    reference_energy = Fraction(0)
    face_count = 0
    nonidentity_face_count = 0
    nonidentity_reference_faces = 0
    for vertex in vertices:
        for first in range(4):
            for second in range(first + 1, 4):
                if vertex[first] == width or vertex[second] == width:
                    continue
                face = plaquette(outgoing, vertex, first, second)
                changed_face = plaquette(changed, vertex, first, second)
                reference_face = plaquette(reference, vertex, first, second)
                if not curved_reference:
                    assert reference_face == ONE
                assert changed_face == conjugate(gauges[vertex], face)
                assert changed_face[0] == face[0]
                energy += 1 - face[0]
                reference_energy += 1 - reference_face[0]
                face_count += 1
                nonidentity_face_count += int(face != ONE)
                nonidentity_reference_faces += int(reference_face != ONE)

    total_energy = energy + reference_energy
    total_squared_difference = sum(chord_squared(changed[edge], reference[edge])
                                   for edge in edges)
    assert total_energy > 0
    assert total_energy <= Fraction(1, 16 * width * width)
    assert total_squared_difference <= 70 * width * width * total_energy
    assert any(gauges[vertex] != ONE for vertex in vertices)
    noncommuting = False
    values = list(dict.fromkeys(raw.values()))
    for p in values:
        for q in values:
            noncommuting |= multiply(p, q) != multiply(q, p)
    assert noncommuting
    assert (reference_energy > 0) == curved_reference
    return {"width": width, "vertices": len(vertices), "edges": len(edges),
            "faces": face_count, "nonidentity_faces": nonidentity_face_count,
            "nonidentity_reference_faces": nonidentity_reference_faces,
            "curved_reference": curved_reference,
            "all_boundary_gauges_identity": True,
            "all_plaquettes_exactly_gauge_conjugate": True,
            "noncommuting_edge_values": True,
            "principal_log_energy_condition": True,
            "squared_link_bound_constant_70": True,
            "arithmetic": "fractions.Fraction; no floating-point arithmetic"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = {"input_commit": "5a620493a0e5f4989ec6ce00855f7a285c111afc",
              "claim": "Finite boundary-fixed noncommuting SU(2) gauge fixtures",
              "fixtures": [run(width) for width in (2, 3, 4)]
                          + [run(3, curved_reference=True)],
              "scope": "Analytic proof and source uniformity are not certified by this replay."}
    output = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
