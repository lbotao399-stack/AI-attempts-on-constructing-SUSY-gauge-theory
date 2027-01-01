"""Parse the 24 signed rows of ShearPerm.lean and check integer two-forms.

Run python3 -I -B check_permutations.py with SymPy 1.14.0. A column of A is
the original signed axis assigned to that canonical axis. Orientation is
checked by the integer determinant independently of the Lean spin rotations.
These tests concern the charged-line reduction, not gauge integrals.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import re

from sympy import Matrix, eye, zeros


HERE = Path(__file__).resolve().parent
AXES = range(4)
EDGES = tuple(combinations(AXES, 2))
PATH = "pathLabel"
TRIANGLE = "triangleLabel"
BITS = r"(?:true|false)(?:,(?:true|false)){5}"
ENTRY = r"\([0-3],(?:true|false)\)"
ROW = re.compile(
    rf"\|\s+\(({BITS})\)\s+=>\s+\(!\[({ENTRY}(?:,{ENTRY}){{3}})\],({PATH}|{TRIANGLE})\)"
)


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def label(text):
    return tuple(int(x == "true") for x in text.split(","))


def target(filename, name):
    source = (HERE / filename).read_text(encoding="utf-8")
    match = re.findall(rf"^def {name} : Label := \(({BITS})\)$", source, re.MULTILINE)
    require(len(match) == 1, (filename, name))
    return label(match[0])


def read_table():
    source = (HERE / "ShearPerm.lean").read_text(encoding="utf-8")
    rows = source.split("def shearChoice :", 1)[1].split("def shearAxis", 1)[0]
    rows = [line.strip() for line in rows.splitlines()[1:] if line.strip()]
    require(rows.pop() == "| _ => (fun i => (i,false),pathLabel)", "fallback")
    result = {}
    for row in rows:
        match = ROW.fullmatch(row)
        require(match is not None, row)
        key, entries, family = match.groups()
        key = label(key)
        require(key not in result, ("duplicate", key))
        signed = zeros(4)
        axes = re.findall(r"\(([0-3]),(true|false)\)", entries)
        for i, (axis, reverse) in enumerate(axes):
            signed[int(axis), i] = -1 if reverse == "true" else 1
        result[key] = family, signed
    return result


def lift(bits):
    """The signed upper entries of MagneticLift in 01,02,03,12,13,23 order."""
    a, b, c, d, e, f = bits
    upper = Matrix([[0, a, b * (-1)**(1-a*f), c * (-1)**(a*f+b*e)],
                    [0, 0, d, e], [0, 0, 0, f], [0, 0, 0, 0]])
    return upper - upper.T


def solution_count(source, target_matrix):
    """Search all 384 signed permutations, including reversed orientations."""
    m, t = source.tolist(), target_matrix.tolist()
    count = 0
    for p in permutations(AXES):
        inversions = sum(p[i] > p[j] for i, j in EDGES)
        for s in product((-1, 1), repeat=4):
            if all(s[i]*s[j]*m[p[i]][p[j]] == t[i][j] for i, j in EDGES):
                require((-1)**inversions * s[0]*s[1]*s[2]*s[3] == 1, (p, s))
                count += 1
    return count


def main():
    table = read_table()
    targets = {PATH: lift(target("TwistPath.lean", PATH)),
               TRIANGLE: lift(target("ShearTriangle.lean", TRIANGLE))}
    require(tuple(targets[PATH][i, j] for i, j in EDGES) == (1, 1, 0, 0, 0, 1), PATH)
    require(tuple(targets[TRIANGLE][i, j] for i, j in EDGES) == (1, 1, -1, 0, 0, 1),
            TRIANGLE)
    families = Counter()
    flips = solutions = 0
    for key in product((0, 1), repeat=6):
        graph = zeros(4)
        for (i, j), bit in zip(EDGES, key):
            graph[i, j] = graph[j, i] = bit
        odd = graph.det() % 2
        m = lift(key)
        pf = m[0, 1]*m[2, 3] - m[0, 2]*m[1, 3] + m[0, 3]*m[1, 2]
        require(pf == odd, ("integral Pf", key))
        if not odd or sum(key) in (2, 6):
            require(key not in table, ("out of scope", key))
            families["even" if not odd else ("matching" if sum(key) == 2 else "K4")] += 1
            continue
        degrees = tuple(sorted(sum(graph[:, i]) for i in AXES))
        expected = {(1, 1, 2, 2): PATH, (1, 2, 2, 3): TRIANGLE}[degrees]
        name, a = table[key]
        require(name == expected, ("family", key))
        families[name] += 1
        require(a.T*a == eye(4) and a.det() == 1, ("orientation", key))
        require(a.T*m*a == targets[name], ("lift", key))
        count = solution_count(m, targets[name])
        require(count == (4 if name == PATH else 2), ("solutions", key, count))
        solutions += count
        for j in AXES:
            wrong = a.copy()
            wrong[:, j] = -wrong[:, j]
            require(wrong.det() == -1 and wrong.T*m*wrong != targets[name],
                    ("undetected column reversal", key, j))
            flips += 1
    require(families == {"even": 36, "matching": 3, "K4": 1, PATH: 12, TRIANGLE: 12},
            families)
    require((len(table), solutions, flips) == (24, 72, 96), "control counts")
    print("labels=64 even=36 odd=28 matching=3 K4=1 path=12 triangle=12")
    print(f"parsed_rows={len(table)} signed_candidates={len(table)*384} "
          f"oriented_solutions={solutions} rejected_single_flips={flips}")


if __name__ == "__main__":
    main()
