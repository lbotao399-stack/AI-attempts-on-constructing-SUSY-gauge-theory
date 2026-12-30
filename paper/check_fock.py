#!/usr/bin/env python3
"""Exact finite examples for fock.md. Run python3 -I -B paper/check_fock.py."""
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_finite import exponential, multiply


def pair(n):
    return sp.diag(*([sp.Matrix([[0, 1], [-1, 0]])] * (n//2)))


def wedge(W):
    """Oriented exterior product of columns, from minors."""
    result = {}
    for ix in combinations(range(W.rows), W.cols):
        c = sp.expand(W.extract(ix, range(W.cols)).det())
        if c:
            result[sum(1 << i for i in ix)] = c
    return result


def scale(c, state):
    return {bits: sp.expand(c * a) for bits, a in state.items() if c*a}


def letter(state, i, create):
    """Act on occupation-number states in increasing order."""
    bit = 1 << i
    return {bits ^ bit: (-1)**(bits & (bit - 1)).bit_count() * a
            for bits, a in state.items() if bool(bits & bit) != create}


def amplitude(state, word, p):
    for i in reversed(word):
        if i < p:
            state = scale((-1)**(i % 2), letter(state, i ^ 1, True))
        else:
            state = letter(state, i, False)
    return state.get((1 << p) - 1, 0)


def raw_amplitude(state, word, p):
    for i in reversed(word):
        y = letter(state, i, False)
        for k, v in letter(state, i ^ 1, True).items():
            y[k] = y.get(k, 0) + (-1)**(i % 2)*v
        state = y
    return state.get((1 << p) - 1, 0)


def compare_words(D, C, state, p):
    n = C.rows
    moment = shifted_moments(C*D, C)
    weight = exponential(C*D)
    full = (1 << n)-1
    ref = exponential(C)[full]
    index = (C*(-pair(n))*(sp.eye(n)-D)).trace().expand() if (D+D.H-2*D.H*D).expand() == sp.zeros(n) else None
    count = nonzero = 0
    for k in range(n+1):
        for ix in combinations(range(n), k):
            x = moment(ix)
            assert sp.expand(x-amplitude(state, ix, p)) == 0, (n, p, ix, x)
            mask = sum(1 << j for j in ix)
            raw = multiply({full ^ mask: weight.get(full ^ mask, 0)}, {mask: 1}).get(full, 0)
            assert sp.expand(raw-ref*raw_amplitude(state, ix, p)) == 0
            if x:
                if index is not None:
                    assert sum(1 if i < p else -1 for i in ix) == index
                nonzero += 1
                assert sp.expand(moment(ix[::-1])-amplitude(state, ix[::-1], p)) == 0
                assert moment(ix[::-1]) == (-1)**(k*(k-1)//2)*x
            count += 1
    for i in range(n):
        assert moment([i, i]) == amplitude(state, [i, i], p) == raw_amplitude(state, [i, i], p) == 0
    assert nonzero and bool(moment([])) == bool(sp.expand(D.det()))
    return count, nonzero


def shifted_moments(M, C):
    """Use lambda, xi directly. No inverse, determinant or covariance."""
    n = C.rows
    top = (1 << n) - 1
    factor = exponential(C)[top] * exponential(-C)[top]
    weight = exponential(sp.diag(M, -C))
    full = (1 << (2*n)) - 1

    def value(word):
        poly = {0: 1}
        for i in word:
            poly = multiply(poly, {1 << i: 1, 1 << (n+i): 1})
        result = 0
        for bits, coeff in poly.items():
            c = weight.get(full ^ bits, 0)
            if c:
                result += multiply({full ^ bits: c}, {bits: coeff})[full]
        return sp.expand(result / factor)

    return value


def check_space(W, p):
    n, r = W.shape
    J = pair(n)
    P = (W*W.H).expand()
    G = sp.diag(sp.eye(p), -sp.eye(n-p))
    C = G*J
    D = G*(P-(sp.eye(n)-G)/2)
    assert W.H*W == sp.eye(r) and P*J == J*P.conjugate() and (P*P).expand() == P
    assert (C*D).T == -C*D and (G*D+D*G-2*D*G*D).expand() == sp.zeros(n)
    assert (G*(sp.eye(n)-D)).trace() == p-r
    state = wedge(W)
    # Check (117.7) against the actual degree-r part, including the empty wedge.
    top = (1 << r) - 1
    assert exponential(W.H*J*W.conjugate())[top] == 1
    assert {m: a for m, a in exponential(P*J).items() if m.bit_count() == r} == state
    if r:
        V = sp.diag(sp.I, sp.eye(r-1))
        V[:2, :2] = V[:2, :2] * sp.Matrix([[3, -4], [4, 3]])/5
        moved = W*V
        pf = exponential(moved.H*J*moved.conjugate())[top]
        assert pf == sp.conjugate(V.det()) == -sp.I and pf != V.det()
        assert scale(pf, wedge(moved)) == state

    return compare_words(D, C, state, p)


def rotation():
    q = sp.Matrix([[3*sp.I, -4], [4, -3*sp.I]]) / 5
    return sp.diag(q, sp.eye(2)) * sp.kronecker_product(sp.Matrix([[3, -4], [4, 3]])/5, sp.eye(2))


def check_words():
    cases = [sp.eye(4)[:, [2*j+k for j, use in enumerate(bits) if use for k in (0, 1)]]
             for bits in product((0, 1), repeat=2)]
    cases.append(rotation()[:, :2])
    # Two independent chiral rotations mix pure holes and particles with a graph.
    U = sp.diag(rotation(), rotation().T)
    R = sp.eye(8)
    first = [0, 1, 4, 5]
    for i, j in product(range(4), repeat=2):
        R[first[i], first[j]] = rotation()[i, j]
    for ix in ([0, 1], [0, 1, 6, 7], [0, 1, 2, 3, 6, 7]):
        cases.append((U*R)[:, ix])
    graph = U*sp.kronecker_product(sp.Matrix([[3, -4], [4, 3]])/5, sp.eye(4))
    cases.append(graph[:, :4])
    counts = [check_space(W, W.rows//2) for W in cases]
    print(f"{len(cases)} occupied spaces, {sum(n for n, _ in counts)} increasing words, "
          f"{sum(z for _, z in counts)} nonzero, reversed and repeated letters checked")


def check_evolution():
    # Exact e^(u h) for three pairs. Compare by an exterior expansion in
    # the original spin basis, before taking any large-time limit.
    R = sp.diag(rotation(), sp.eye(2)) * sp.diag(sp.eye(2), rotation())
    J = pair(6)
    assert (R.H*R).expand() == sp.eye(6) and (R*J*R.T).expand() == J
    for signs in product((1, -1), repeat=3):
        weights = [sp.Integer(i+2)**s for i, s in enumerate(signs)]
        E = R*sp.diag(*(w*sp.eye(2) for w in weights))*R.H
        V = R[:, [2*i+k for i, s in enumerate(signs) if s > 0 for k in (0, 1)]]
        scalar = prod(w**2 for w in weights if w > 1)
        evolved = scale(1/sp.sympify(scalar), exponential((E*J*E.T).expand()))
        occupied = wedge(V)
        G = sp.diag(1, 1, -1, -1, -1, -1)
        occupation = R*sp.diag(*(w**2/(1+w**2)*sp.eye(2) for w in weights))*R.H
        D = (G*(occupation-(sp.eye(6)-G)/2)).expand()
        normalized = scale(scalar/prod(1+w**2 for w in weights), evolved)
        assert compare_words(D, G*J, normalized, 2)[0] == 64
        tanh = 2*occupation-sp.eye(6)
        assert (G*D+D*G-2*D*G*D-G*(sp.eye(6)-tanh*tanh)/2).expand() == sp.zeros(6)
        error = [evolved.get(k, 0)-occupied.get(k, 0) for k in set(occupied) | set(evolved)]
        assert sp.expand(sum(c*sp.conjugate(c) for c in error)) == prod(
            1+min(w, 1/w)**4 for w in weights)-1
    print("8 three-pair spectra, 512 words, tanh formula, chiral defect, exterior norm and phase checked")


if __name__ == "__main__":
    check_words()
    check_evolution()
