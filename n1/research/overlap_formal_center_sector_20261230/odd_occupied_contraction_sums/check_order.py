"""Three-list Wick signs checked against the augmented exterior product.

Use one color and one chiral spin pair of the free L=3, p=(0,0,0,pi)
symbol. The three coupled aliases have q4=-pi/3,pi/3,pi. The others
have zero box coefficient and decouple. Take the raw plus spin row
with J12=+1. A displacement at q4=pi tests the algebra of the graph,
not the stationary value of the graph or an odd-sector flat field.
"""

import json
from itertools import combinations

import sympy as s


def clean(ket):
    return {k: v for k, x in ket.items() if (v := s.expand(x)) != 0}


def add(ket, scale, other):
    out = dict(ket)
    for k, v in other.items():
        out[k] = out.get(k, 0) + scale * v
    return clean(out)


def act(ket, create, column):
    """Canonical exterior action, with antilinear removal."""
    out = {}
    for occupied, value in ket.items():
        for i, x in enumerate(column):
            bit = 1 << i
            if x == 0 or bool(occupied & bit) == create:
                continue
            sign = (-1)**((occupied & (bit-1)).bit_count())
            k = occupied ^ bit
            out[k] = out.get(k, 0) + sign * value * (x if create else s.conjugate(x))
    return clean(out)


def wedge(columns):
    ket = {0: s.S.One}
    for j in reversed(range(columns.cols)):
        ket = act(ket, True, columns[:, j])
    return ket


def augmented(ket, af, ag):
    """Recover every output coordinate by appending its complement."""
    out = {}
    for occupied, value in ket.items():
        slots = [i for i in range(6) if occupied & (1 << i)]
        for test in combinations(range(2), 4-len(slots)):
            # [e_minus wedge e_plus] = -1. All other tests have sign +1.
            sign = -1 if test == (0,) else 1
            missing = 3 ^ sum(1 << i for i in test)
            cols = af[:, slots].row_join(ag[:, list(test)])
            out[missing] = out.get(missing, 0) + sign * value * cols.det()
    return clean(out)


def check(displacement):
    q = (-s.pi/3, s.pi/3, s.pi)
    c = s.diag(*(s.cos(x) for x in q))
    b = s.diag(*(s.I*s.sin(x) for x in q))
    wilson = (-c).row_join(b).col_join((-b).row_join(c))
    assert wilson**2 == s.eye(6)
    p = (s.eye(6)+wilson)/2
    x = s.diag(s.I*s.sqrt(3), -s.I*s.sqrt(3), 0)
    basis = s.eye(3).col_join(x) * s.diag(s.Rational(1, 2), s.Rational(1, 2), 1)
    assert basis*basis.H == p
    t = s.Matrix([((1+2*s.cos(a))/3)**4/s.sqrt(3) for a in q])
    assert t[2] != 0 and (t.H*x*t)[0] == 0
    h = s.diag(1, 0)
    graph = s.zeros(6)
    graph[5, 2] = displacement
    assert (s.eye(6)-p)*graph*p == graph
    dress = s.eye(6)+graph
    af, ag = s.diag(s.eye(3), t.H), s.diag(t, s.eye(1))
    compression = (af*dress*basis).row_join(ag[:, 1])
    scalar = compression.det()
    assert scalar == s.Rational(1, 4)
    inverse = compression.inv()
    k = basis*inverse[:3, :]
    row = s.eye(2)[:, 1]*inverse[3:, :]
    m = dress*k*af
    hole, particle = dress*k*ag*h, row*af
    y = -row*ag*h
    assert m*m == m and m != m.H and m*dress*p == dress*p
    assert m[5, 2] == displacement
    assert h*particle == s.zeros(2, 6) and hole*h == hole
    assert particle*hole == s.zeros(2)
    assert y[1, 0] == t[2]**2*displacement
    initial = wedge(dress*basis)
    reference = {i: scalar*v for i, v in wedge((s.eye(2)+y)[:, :1]).items()}
    assert augmented(initial, af, ag) == reference

    def arguments(word, variant=""):
        slots = []
        for group, kind, i in word:
            create = kind == "+"
            arg = s.eye(6)[:, i]
            if ((group == "P" and variant != "omit_P")
                    or (group == "R" and variant == "project_R")):
                arg = (s.eye(6)-p if create else p)*arg
            slots.append((group, create, arg))
        return slots

    def direct(word):
        ket = initial
        for _, create, arg in reversed(arguments(word)):
            ket = act(ket, create, arg)
        return augmented(ket, af, ag)

    def wick(word, variant=""):
        cov = m.H if variant == "adjoint" else m

        def expand(slots):
            if not slots:
                return reference
            left, create, u = slots[0]
            end = particle*u if create else hole.H*u
            out = act(expand(slots[1:]), create, end)
            for j, (right, make, v) in enumerate(slots[1:], 1):
                if make == create:
                    continue
                a, d = (u, v) if create else (v, u)
                op = cov if create else s.eye(6)-cov
                if right == "Q" and ((left == "Q" and variant != "ordered_Q")
                                     or (left != "Q" and variant == "antisym_cross")):
                    op = op - s.eye(6)/2
                weight = (d.H*op*a)[0]
                sign = 1 if variant == "unsigned" else (-1)**(j-1)
                out = add(out, sign*weight, expand(slots[1:j]+slots[j+1:]))
            return out

        slots = arguments(word, variant)
        result = expand(slots)
        # The comparison suffix here has just two opposite canonical letters.
        # Its ordered product is the antisymmetric symbol plus half the CAR.
        if len(word) == 4 and word[2][2] == word[3][2] and variant != "omit_half":
            result = add(result, s.Rational(1, 2), expand(slots[:2]))
        return result

    def relative(word, variant="", key=1):
        return s.expand(wick(word, variant).get(key, 0)/scalar)

    # R raw, P projected, Q comparison. The first word crosses (13)(24).
    crossed = (("R", "+", 1), ("P", "-", 4), ("Q", "-", 1), ("Q", "+", 4))
    repeated = (("R", "+", 1), ("P", "-", 1), ("Q", "+", 1), ("Q", "-", 1))
    shifted = (("R", "+", 2), ("P", "-", 2), ("Q", "+", 2), ("Q", "-", 5))
    raw_plus, raw_minus = (("R", "+", 2),), (("R", "-", 5),)
    for word in (crossed, repeated, shifted, raw_plus, raw_minus):
        assert wick(word) == direct(word)
    controls = {
        "crossed": relative(crossed),
        "unsigned": relative(crossed, "unsigned"),
        "project_raw": relative(crossed, "project_R"),
        "omit_projector": relative(crossed, "omit_P"),
        "repeated": relative(repeated),
        "omit_half": relative(repeated, "omit_half"),
        "ordered_symbol": relative(repeated, "ordered_Q"),
        "antisym_cross": relative(repeated, "antisym_cross"),
    }
    assert list(controls.values()) == [s.Rational(a, b) for a, b in (
        (-3, 4), (3, 4), (-9, 16), (-1, 1), (1, 4), (-1, 4), (3, 4), (9, 16))]
    # The crossed scalar alone is blind to replacing M by its adjoint.
    assert relative(crossed, "adjoint") == relative(crossed)
    assert relative(shifted) == displacement
    assert relative(shifted, "adjoint") == 0
    for word, key in ((raw_plus, 3), (raw_minus, 0)):
        assert relative(word, key=key) == displacement*t[2]
        assert relative(word, "project_R", key) == 0
    return {name: str(value) for name, value in controls.items()}


if __name__ == "__main__":
    flat = check(s.S.Zero)
    d = s.Rational(1, 7)
    assert check(d) == flat
    output = {"controls": flat, "displaced": str(d), "displaced_adjoint": "0",
              "full_ket_checks": 10, "raw_ends_over_alias_weight": str(d),
              "scope": "free Fourier block and algebraic displacement"}
    print(json.dumps(output,sort_keys=True,separators=(',',':')))
