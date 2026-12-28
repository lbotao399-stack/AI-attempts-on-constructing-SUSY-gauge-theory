"""Finite algebra for Thread, Pin, Bridge and the separated trace test.

Issue 305, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Test actual four-sign half-overlap blocks and independent finite matrix
models. No test proves an integration estimate or an infinite limit.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import hashlib
import re
import runpy

import numpy as np

ROOT = Path(__file__).resolve().parent
counts = Counter()
rng = np.random.default_rng(3051228)
J = np.array([[0., 1.], [-1., 0.]])


def check(name, condition):
    if not condition:
        raise AssertionError((name, counts))
    counts[name] += 1


def equal(name, a, b):
    check(name, np.allclose(a, b, atol=3.e-9, rtol=3.e-9))


def inputs():
    def verify(name, code):
        data = (ROOT / name).read_bytes()
        actual = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
        check("blob", actual == code)
    for stem in ["thread", "pin", "bridge", "collapse"]:
        text = (ROOT / f"overlap_window_{stem}_dec28.md").read_text()
        refs = re.findall(r"\]\(([^)]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", text)
        check("inputs", len(refs) >= 15)
        for file, sha in refs:
            verify(file, sha)
    program = "check_overlap_antiperiodic_tags_dec25.py"
    verify(program, "98391894a481f81b57d706c7c7bed7540609cdeb")
    return runpy.run_path(str(ROOT / program))


def quat(m, n):
    a, b = rng.normal(size=(2, m, n)) + 1j*rng.normal(size=(2, m, n))
    z = np.empty((2*m, 2*n), complex)
    z[::2, ::2], z[::2, 1::2] = a, b
    z[1::2, ::2], z[1::2, 1::2] = -b.conj(), a.conj()
    return z/np.sqrt(4*n)


def radius(x):
    return np.linalg.norm(x)/np.sqrt(2)


def unit():
    x = quat(1, 1)
    return x/radius(x)


def det(x):
    value = np.linalg.det(x)
    check("paired determinant", abs(value.imag) < 1.e-8*(1 + abs(value.real))
          and value.real >= -1.e-10)
    return value.real


def spin(a, sigma):
    r = radius(a)
    u = -sigma*J@a.conj()/r
    equal("unit rotation", u.conj().T@u, np.eye(2))
    equal("partner convention", u[:, 1], -J@u[:, 0].conj())
    coefficient = u[0]@a[1] - u[1]@a[0]
    equal("returned signed reading", sigma*coefficient/3, -2*r/3)
    return u


def crossing():
    # An independent check of the sign using a full determinant
    # with vanishing local-to-return block in its last entry.
    for sigma in (-1, 1):
        for _ in range(64):
            r, t = quat(1, 1), quat(1, 1)
            a = sigma*J@r
            u = spin(a, sigma)
            for z in [-1., -.4, .15, .5, 1., 1/radius(r)]:
                m = np.block([[t, z*r], [u.T@t, np.eye(2)]])
                equal("linear and quadratic signs", det(m), (1-z*radius(r))**2*det(t))


def rectangular(m, n):
    # Rectangular (3), (6), (7) for arbitrary compatible graphs.
    # Use full creator and removal arguments, not only the band arguments.
    x, s = quat(m, m), quat(n, m)
    z = s@x@s.conj().T
    im, inn = np.eye(2*m), np.eye(2*n)
    zero = np.zeros_like(s)
    fine = np.vstack((im, x))
    coarse = np.vstack((inn, z))
    empty = np.vstack((-z.conj().T, inn))
    af = np.block([[im, np.zeros_like(im)], [zero, s]])
    ag = np.block([[s.conj().T, zero.T], [np.zeros_like(inn), inn]])
    h = coarse@np.linalg.inv(coarse.conj().T@coarse)@coarse.conj().T
    a = np.column_stack((af@fine, ag@empty))
    inv = np.linalg.inv(a)
    k, t = fine@inv[:2*m], empty@inv[2*m:]
    equal("zero graph displacement", t@ag@h, 0)
    mark, eh, ep = k@af, k@ag@h, t@af
    rho = np.column_stack((fine, np.zeros_like(fine)))
    rhoc = np.column_stack((coarse, np.zeros_like(coarse)))
    equal("orthogonal transmitted ends", eh@ep, 0)
    equal("quasi-free creation first", mark + eh@rhoc@ep, rho)
    equal("quasi-free removal first", np.eye(4*m)-mark + eh@(np.eye(4*n)-rhoc)@ep,
          np.eye(4*m)-rho)
    # Three letters V, x_1, x_2 for Pin, both charge assignments.
    p = quat(2*m, 1)
    v = quat(2*m, 1)
    for first, second, trans, right in [
        (np.eye(4*m)-mark, np.eye(4*n)-rhoc, ep, np.eye(4*m)-rho),
        (mark.T, rhoc.T, eh.T, rho.T),
    ]:
        left = eh if trans is ep else ep.T
        contractions = v.T@right@p
        direct = trans@p@J.T@contractions.T
        # In V x_1 x_2 the ordered sum is l_1 x_2 - l_2 x_1.
        raw = np.outer(p[:, 1], contractions[:, 0]) - np.outer(p[:, 0], contractions[:, 1])
        equal("ordered V x1 x2", direct, trans@raw)
        split = trans@p@J.T@(v.T@first@p).T + trans@p@J.T@(v.T@left@second@trans@p).T
        equal("one plus three-slot comparison", split, direct)


def ap(data, strength):
    shape = (2, 2, 2, 4)
    links = {(x, i): data["adjoint"](rng, strength)
             for x in product(*map(range, shape)) for i in range(4)}
    d, sites, _ = data["overlap"](lambda x, i: links[x, i], shape)
    ci = np.kron(np.eye(len(sites)), np.kron(data["INVERSE"], np.eye(3)))
    k = np.linalg.inv(d)-np.eye(len(d))
    r = k@ci
    equal("four-axis charge skew", r.T, -r)
    for sigma in [-1, 1]:
        def line(i, sign, c):
            start = 12*i + (0 if sign == 1 else 6)
            return np.array([start+c, start+3+c])

        for _ in range(24):
            x, y, w, v, l, h = rng.choice(len(sites), 6, replace=False)
            c1, c2 = rng.integers(3, size=2)
            first = line(x, sigma, c1)
            # Compare all admissible offsets before division, as in Pin (5).
            def response(index):
                return radius(r[np.ix_(first, line(index, -sigma, c1))])
            v = max((i for i in range(len(sites)) if i not in (x, y, w, l, h)),
                    key=response)
            check("offset before normalization", response(v) > 1.e-6)
            rows = np.stack([line(w, sigma, j) for j in range(3)])
            cols = np.stack([line(v, -sigma, j) for j in range(3)])
            last = line(y, -sigma, c2)
            old1, old2 = line(l, sigma, c2), line(h, -sigma, c1)
            path = data["adjoint"](rng)
            base = np.concatenate([first, old1, rows.flatten()])
            top = np.concatenate([last, old2, cols.flatten()])
            big = r[np.ix_(base, top)]
            big[:, 2:4] *= rng.uniform(-.9, .9)
            big[2:4, 2:4] += np.eye(2)
            block = r[np.ix_(first, cols[c1])]
            equal("physical quaternion", block@J, J@block.conj())
            u = spin(sigma*J@block, sigma)
            uncut = det(big[:4, :4])
            for c in range(3):
                g = slice(4+2*c, 6+2*c)
                ends = np.column_stack((big[:, :4], big[:, g]))
                trace = sum(det(np.vstack((ends[:4], ends[4+2*i:6+2*i])))
                            for i in range(3))
                new = np.vstack((ends[:4], u.T@np.kron(path[:, c], np.eye(2))@ends[4:]))
                added = det(new)
                check("color trace with older shift", added <= trace+1.e-10)
                coeffs = []
                for t in [-1., 1., 0., .2, .5, 1.5]:
                    b = new.copy()
                    b[:, 4:] *= t
                    b[4:, 4:] += np.eye(2)
                    coeffs.append(det(b))
                slope = (coeffs[1]-coeffs[0])/2
                for t, value in zip([-1., 1., 0., .2, .5, 1.5], coeffs):
                    equal("polynomial under older insertion", value,
                          uncut+t*slope+t**2*added)
                    check("positive majorant", value <= uncut+t*slope+t**2*trace+1.e-10)


def near_identity(a, b, c, d):
    # Test normalized products on the graph and on the full remainder.
    mat = np.eye(4, dtype=complex)
    graph = np.zeros((2, 2), dtype=complex)
    base = np.eye(2, dtype=complex)
    for j in range(6*a, a, -1):
        aa, ba, ca, da = np.eye(2)+b*unit()/j, c*unit(), b*unit()/j, d*unit()
        mat = np.block([[aa, ba], [ca, da]])@mat
        turn = aa + ba@graph
        graph = (ca+da@graph)@np.linalg.inv(turn)
        base = turn@base
        equal("invariant graph", mat[:, :2], np.vstack((base, graph@base)))
        check("graph decay", radius(graph) < (4*b+1)/(j-1))
    val = np.linalg.svd(base, compute_uv=False)
    check("bounded inverse on leading space", val.min() > .1)
    equal("spin matrix reality", base@J, J@base.conj())


def budgets():
    for _ in range(20):
        scales = [int(rng.integers(1, 100))]
        for _ in range(5):
            scales.append(12*scales[-1] + int(rng.integers(1, 300)))
        for i, j in product(scales, repeat=2):
            # All powers are measured in negative log units.
            a, b = min(i, 6*j), max(i, 6*j)
            power = 6*(i+6*j-j)-4*b-6*a-Fraction(i+6*j, 5)
            lower = Fraction(23*j if i <= j else 9*i-36*j, 5)
            check("sequential gaps", power >= lower > 0)
        for i in scales:
            n = 5*i
            check("linear units", 4*n-2*Fraction(3*n, 2) == n)
            check("quadratic units", 4*n-3*n == n)


if __name__ == "__main__":
    data = inputs()
    for m in range(3, 10):
        for n in range(1, m):
            rectangular(m, n)
    crossing()
    for st in [.02, .11, .4]:
        ap(data, st)
    for a in [11, 31, 80, 130, 330]:
        near_identity(a, .4, .08, .12)
    budgets()
    for label, count in sorted(counts.items()):
        print(label, count)
    print("Passed", sum(counts.values()), "checks in", len(counts), "groups")
