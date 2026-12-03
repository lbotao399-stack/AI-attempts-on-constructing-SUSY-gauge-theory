"""Check a joined center swap and all exterior grades with exact weights."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
import runpy

helpers = runpy.run_path(str(Path(__file__).with_name('check_open_box_center_ward.py')))
cells = helpers['cells']
boundary = helpers['boundary']
components = helpers['components']
span = helpers['span']


def box_fixture():
    # Three neighboring parallel links. The third lies in a boundary plane.
    faces = list(cells((4, 4, 4, 4), 2))
    idx = {face: i for i, face in enumerate(faces)}
    selected = [((1, y, 2, 2), (0,)) for y in (2, 1, 0)]
    stars = [sum(1 << i for i, face in enumerate(faces) if edge in boundary(face))
             for edge in selected]
    boundary_faces = sum(1 << i for i, (base, axes) in enumerate(faces)
                         if any(base[a] in (0, 4) for a in range(4) if a not in axes))
    focus = stars[0]  # all six incident faces, to compare as one joint vector
    active = stars[0] | stars[1] | stars[2]
    near = [0] * len(faces)
    for cube in cells((4, 4, 4, 4), 3):
        face_ids = [idx[f] for f in boundary(cube)]
        mask = sum(1 << i for i in face_ids) & active
        for i in face_ids:
            if mask & (1 << i):
                near[i] |= mask
    states = sorted(span(stars))
    assert len(states) == 8
    def swap_mask(disagreement):
        result = 0
        blocked = False
        for component in components(disagreement, near):
            if component & focus:
                if component & boundary_faces:
                    blocked = True
                else:
                    result |= component
        return result, blocked
    decisions = {state: swap_mask(state) for state in states}
    assert all(mask in states and not mask & boundary_faces for mask, _ in decisions.values())
    assert any(blocked for _, blocked in decisions.values())
    assert any(mask for mask, _ in decisions.values())
    return states, boundary_faces, focus, decisions


def joint_fixture():
    states, boundary_faces, focus, decisions = box_fixture()
    # A shared exterior Wilson factor depends on both boundaries.
    def exterior(x, y):
        return 7 if (x & boundary_faces) == (y & boundary_faces) else 2
    weights = {x: 2 ** (18 - x.bit_count()) for x in states}
    global_law = defaultdict(int)
    free_law = defaultdict(int)
    old_global_law = defaultdict(int)
    total, mismatch, reached = 0, 0, 0
    for x, y, u, v in product(states, repeat=4):
        w = exterior(x, y) * weights[x] * weights[y] * weights[u] * weights[v]
        first, bad1 = decisions[x ^ u]
        second, bad2 = decisions[y ^ v]
        xx, yy, uu, vv = x ^ first, y ^ second, u ^ first, v ^ second
        assert decisions[xx ^ uu] == (first, bad1) and decisions[yy ^ vv] == (second, bad2)
        assert w == exterior(xx, yy) * weights[xx] * weights[yy] * weights[uu] * weights[vv]
        post, pre = (xx & focus, yy & focus), (u & focus, v & focus)
        assert post == pre or bad1 or bad2
        old_global_law[x & focus, y & focus] += w
        global_law[post] += w
        free_law[pre] += w
        total += w
        mismatch += w * (post != pre)
        reached += w * (bad1 or bad2)
    assert global_law == old_global_law
    assert global_law.keys() == free_law.keys()
    difference = sum(abs(global_law[k] - free_law[k]) for k in global_law)
    assert 0 < difference <= 2 * mismatch <= 2 * reached <= 2 * total
    # The exact density-ratio identity gives the entropy chain rule on taking logs.
    def marginals(law):
        first, second = defaultdict(int), defaultdict(int)
        for (i, j), weight in law.items():
            first[i] += weight
            second[j] += weight
        return first, second
    left, right = marginals(global_law)
    free_left, free_right = marginals(free_law)
    for (i, j), weight in global_law.items():
        assert total * free_law[i, j] == free_left[i] * free_right[j]
        joint_ratio = Fraction(weight, free_law[i, j])
        dependence = Fraction(weight * total, left[i] * right[j])
        assert joint_ratio == dependence * Fraction(left[i], free_left[i]) * Fraction(right[j], free_right[j])
    # Coincident copies of a face have product +1; the independent value differs.
    face = focus & -focus
    mean = sum(w * (-1 if i & face else 1) for (i, _), w in free_law.items())
    assert mean * mean < total * total
    return len(states) ** 4


def exterior_check():
    count = 0
    for pairs in product(range(4), repeat=5):
        ordered = sorted(map(Fraction, pairs))
        for floor in (Fraction(1, 3), Fraction(3, 2)):
            coefficients = [floor ** j * prod(ordered[j:]) for j in range(len(ordered) + 1)]
            assert max(coefficients) == prod(max(floor, v) for v in ordered)
            count += 1
    return count


if __name__ == '__main__':
    print(joint_fixture(), 'two-box exchanges, including a shared exterior and coincident marks')
    print(exterior_check(), 'all-grade clipping identities with singular pairs')
