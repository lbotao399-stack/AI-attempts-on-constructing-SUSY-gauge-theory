"""Check the scope of the archived tests and optional arrow. No physical inputs."""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))


def control(name, old, new, expected_line):
    path = HERE / name
    text = path.read_text()
    assert text.count(old) == 1
    try:
        exec(compile(text.replace(old, new), str(path), "exec"),
             {"__name__": "__main__", "__file__": str(path)})
    except AssertionError as error:
        if not expected_line:
            raise
        tb = error.__traceback__
        while tb.tb_next:
            tb = tb.tb_next
        assert tb.tb_frame.f_code.co_filename == str(path)
        assert expected_line in text.splitlines()[tb.tb_lineno-1]
        print("Control detected by", name, old, "->", new)
    else:
        assert not expected_line
        print("Control passes", name, old, "->", new)


def replay(archive):
    import quantum_q as q
    from normal import DIGEST, read

    with ZipFile(archive) as f:
        raw = f.read("rational_c4/C2_complete_exact.json")
    assert sha256(raw).hexdigest() == DIGEST
    data = json.loads(raw)["polynomials"]
    labels = {"E": "e12", "F": "e21", "H": "h1"}

    def polynomial(key):
        return q.read_polynomial([
            [str(c), [(k+labels[a], i, j) for k, a, i, j in w]]
            for w, c in read(data[key]).items()
        ])

    y = [polynomial("partner_Nb1"), polynomial("partner_Nb0")]
    x = [polynomial("C2_Nb"+str(i)) for i in (2, 1, 0)]
    assert x == [q.read_polynomial(p) for p in json.loads((HERE/"x.json").read_text())]
    print("Certificate matches. Y and X term counts", list(map(len, y)), list(map(len, x)))
    assert {q.grade(w) for p in y for w in p} == {(5, 5, 5)}
    assert {q.grade(w) for p in x for w in p} == {(3, 3, 2)}
    assert list(map(q.partner_dual, y)) == [(1, 0), (0, 0)]
    assert not any(any(q.partner_dual(p)) for p in x)
    print("lambda(h M1 + h^2 M0) = h and lambda(X) = 0")

    def multiply(left, right):
        result = defaultdict(Fraction)
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                for w, c in a.items():
                    for v, d in b.items():
                        key, sign = q.canonical(w+v)
                        if sign:
                            result[i+j, key] += c*d*sign
        terms = [{} for _ in range(len(left)+len(right)-1)]
        for (j, w), c in result.items():
            if c:
                terms[j][w] = c
        return terms

    yx = multiply(y, x)
    xx = multiply(x, x)
    assert {q.grade(w) for p in yx for w in p} == {(8, 8, 7)}
    assert not any(any(q.partner_dual(p)) for p in yx)
    assert any(xx)
    print("Ordinary exterior product term counts YX, XX", list(map(len, yx)), list(map(len, xx)))
    print("E(YX) = 0 but E(Y)X = h XX is a nonzero polynomial.")
    print("This comparison does not compute a renormalized product or a quotient class.")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) > 2:
        raise SystemExit("Run python3 -I -B audit_scope.py [nonperturbative-certificates.zip]")
    control("test_np_first_physical.py", "range(1, 12)", "(0,)", None)
    control("test_np_first_physical.py", "mul(-1, qassociator)", "mul(1, qassociator)",
            "assert qsecondary ==")
    control("test_np_cubic.py", "matrix(r, local, -1)", "matrix(r, local, 1)",
            "assert backward ==")
    if len(sys.argv) == 2:
        replay(sys.argv[1])
