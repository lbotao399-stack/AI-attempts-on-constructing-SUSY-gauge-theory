"""Finite rational/free-word checks only; no sampling or analytic theorem verification."""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, product
from pathlib import Path
import sys

PINS = {
    "far_candidate.md": "690f98573a880ecdf6849b63c49adbe3049f7804",
    "actual_quantitative_maxwell.md": "501831e0ab5fa1987532bb0e93731e3199a712a7",
    "center_quotient_covariant_transport.md": "cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9",
    "collective134.md": "97ad7d945335f44be0571344c4142ff9559f9e96",
}


def source_checks(root):
    for name, pin in PINS.items():
        b = (root/name).read_bytes()
        assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest() == pin


def ww(*parts):
    reduced = []
    for q in parts:
        for a in q:
            if reduced and reduced[-1] == -a:
                reduced.pop()
            else:
                reduced.append(a)
    return tuple(reduced)


def inv(word):
    return tuple(-j for j in reversed(word))


def cube_faces():
    pts = list(product((0, 1), repeat=3))
    A, D, C, G, B, F, E, H = pts

    def step(x, i):
        assert x[i] == 0
        return tuple(a + (i == j) for j, a in enumerate(x))

    es = {(x, step(x, i)): (1+k,) for k, (x, i) in
          enumerate((x, i) for x in pts for i in range(3) if x[i] == 0)}

    def edge(x, y):
        return es[(x, y)] if (x, y) in es else inv(es[(y, x)])

    def path(x):
        v, w = A, ()
        for j in range(3):
            if x[j]:
                v1 = step(v, j)
                w = ww(w, edge(v, v1))
                v = v1
        return w

    def face(x, i, j):
        y, z = step(x, i), step(x, j)
        w = step(y, j)
        return ww(path(x), edge(x,y), edge(y,w), edge(w,z), edge(z,x), inv(path(x)))

    faces = [face(A, 0, 2), face(D, 0, 1), inv(face(A, 1, 2)),
             inv(face(C, 0, 2)), inv(face(A, 0, 1)), face(B, 1, 2)]
    assert ww(*faces) == ()
    tree = [(A,B),(A,C),(A,D),(B,E),(B,F),(C,G),(E,H)]
    free = [edge(*e)[0] for e in ((C,E),(D,F),(D,G),(F,H),(G,H))]
    assert set(free) | {edge(*e)[0] for e in tree} == set(range(1,13))
    a,b,c,d,e = free
    represented = [(-b,), (b,d,-e,-c), (c,), (e,-a), (a,), (-d,)]
    assert [tuple(x for x in face if abs(x) in free) for face in faces] == represented
    return free, represented


def check():
    free, faces = cube_faces()
    for f0 in product(range(-2,3), repeat=5):
        f = (*f0, -sum(f0))
        edge_vec = dict(zip(free, (f[4],-f[0],f[2],-f[5],f[3]+f[4]), strict=True))
        assert tuple(sum(edge_vec[abs(a)]*(1 if a>0 else -1) for a in word)
                     for word in faces) == f
        assert sum(x*x for x in edge_vec.values()) <= 3*sum(x*x for x in f)
    # Noncommutative formal log(Π exp X_i) truncated in free words through order 2.
    U = {(): Q(1)}
    for i in range(6):
        V = {(): Q(1), (i,): Q(1), (i,i): Q(1,2)}
        W = {}
        for u, x in U.items():
            for v, y in V.items():
                if len(u+v)<=2:
                    W[u+v] = W.get(u+v, Q(0)) + x*y
        U = W
    for i,j in product(range(6), repeat=2):
        observed = U.get((i,j), Q(0))-Q(1,2)*U[(i,)]*U[(j,)]
        expected = Q((i<j)-(i>j), 2)
        assert observed == expected
    xs = [(1,0,0),(0,1,0),(-1,-1,0),(0,0,0),(0,0,0),(0,0,0)]
    third = Q(sum(xs[i][0]*xs[j][1]-xs[i][1]*xs[j][0]
                 for i,j in combinations(range(6), 2)), 2)
    assert third == Q(1,2)
    assert sum(x*x for f in xs for x in f) == 4
    assert Q(4,16*3)==Q(1,12) and 2*Q(1,12)**2*Q(1,8)**2==Q(1,4608)
    print("12-edge original free-word cube, 3125 compatible curl extensions, "
          "36 noncommuting BCH word coefficients and quantitative positivity arithmetic verified")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: verify_bianchi_raw_curl162.py <exact source directory>")
    source_checks(Path(sys.argv[1]))
    check()
