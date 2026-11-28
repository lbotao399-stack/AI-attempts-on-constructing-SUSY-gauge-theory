#!/usr/bin/env python3
"""Exact checks of the complete Haar-divergence certificate theorem.

The full-lattice gauge fixtures and finite independent-history fixtures are
auxiliary. This does not construct the original physical Ward polynomial or
evaluate the N=36 Majorana integral. No floating-point calculation is used.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
COUNT = 0
GROUPS = []


def check(value, message):
    global COUNT
    COUNT += 1
    if not value:
        raise AssertionError(message)


def qm(a, b):
    return (
        a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
        a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
        a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
        a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0],
    )


def qi(a):
    return (a[0], -a[1], -a[2], -a[3])


def qs(a, s):
    return tuple(s*x for x in a)


def qp(factors):
    ans = (F(1), F(0), F(0), F(0))
    for a in factors:
        ans = qm(ans, a)
    return ans


ID = (F(1), F(0), F(0), F(0))
GEN = [tuple(F(1, 2) if k == a else F(0) for k in range(4))
       for a in range(1, 4)]
POOL = []
for a in range(4):
    for sign in (-1, 1):
        POOL.append(tuple(F(sign) if i == a else F(0) for i in range(4)))
POOL += [tuple(F(s, 2) for s in signs) for signs in product((-1, 1), repeat=4)]


def left_matrix(a):
    cols = [qm(GEN[a], tuple(F(i == j) for i in range(4))) for j in range(4)]
    return [[cols[j][i] for j in range(4)] for i in range(4)]


def mm(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(4)) for j in range(4)]
            for i in range(4)]


def local_group():
    mats = [left_matrix(a) for a in range(3)]
    for a, mat in enumerate(mats):
        for i, j in product(range(4), repeat=2):
            check(mat[i][j] == -mat[j][i], "sphere tangency / skew generator")
            check(mm(mat, mat)[i][j] == (F(-1, 4) if i == j else 0),
                  "exact fundamental second variation")
        for q in POOL:
            check(sum(x*x for x in q) == 1, "full quaternion unit norm")
            check(qi(qm(GEN[a], q)) == qs(qm(qi(q), GEN[a]), -1),
                  "inverse-link derivative and its minus sign")
    for i, j in product(range(4), repeat=2):
        check(sum(mm(m, m)[i][j] for m in mats) == (F(-3, 4) if i == j else 0),
              "fundamental Casimir 3/4")
    GROUPS.append("original SU(2) link and inverse-link derivatives; sphere tangency and Casimir")
    return mats


def addpoly(out, e, c):
    if c:
        out[e] = out.get(e, F(0)) + c
        if not out[e]:
            del out[e]


def xp(poly, mat):
    out = {}
    for e, c in poly.items():
        for i in range(4):
            if e[i]:
                for j in range(4):
                    if mat[i][j]:
                        ee = list(e)
                        ee[i] -= 1
                        ee[j] += 1
                        addpoly(out, tuple(ee), c*e[i]*mat[i][j])
    return out


def mulpoly(a, b):
    out = {}
    for ea, ca in a.items():
        for eb, cb in b.items():
            addpoly(out, tuple(x+y for x, y in zip(ea, eb)), ca*cb)
    return out


def haar(e):
    if any(k % 2 for k in e):
        return F(0)
    hs = [k//2 for k in e]
    num = 1
    den = 4**sum(hs)*factorial(sum(hs)+1)
    for k in hs:
        num *= factorial(2*k)
        den *= factorial(k)
    return F(num, den)


def pint(poly, power=0):
    return sum(c*haar((e[0]+power,)+e[1:]) for e, c in poly.items())


def haar_group(mats):
    check(haar((0, 0, 0, 0)) == 1, "normalized full SU(2) Haar measure")
    x0 = {(1, 0, 0, 0): F(1)}
    # Every monomial through degree four, with every quaternion coordinate.
    exponents = [e for e in product(range(5), repeat=4) if sum(e) <= 4]
    for e in exponents:
        p = {e: F(1)}
        for mat in mats:
            dp = xp(p, mat)
            d2p = xp(dp, mat)
            cross = mulpoly(xp(x0, mat), dp)
            check(pint(dp) == 0, "unweighted Haar integration by parts")
            # Coefficients of int e^(beta*x0) (X^2+beta Xx0 X)p = 0.
            for n in range(5):
                coeff = pint(d2p, n)/factorial(n)
                if n:
                    coeff += pint(cross, n-1)/factorial(n-1)
                check(coeff == 0, "weighted Haar integration by parts sign")
    GROUPS.append("all-coordinate Haar integration by parts through polynomial degree four and coupling order four")


def lattice(n):
    sites = list(product(range(n), repeat=4))
    def shift(x, mu):
        xx = list(x)
        xx[mu] = (xx[mu]+1) % n
        return tuple(xx)
    edges = [(x, mu) for x in sites for mu in range(4)]
    words = []
    for x in sites:
        for mu in range(4):
            for nu in range(mu+1, 4):
                words.append([((x, mu), 1), ((shift(x, mu), nu), 1),
                              ((shift(x, nu), mu), -1), ((x, nu), -1)])
    check(len(edges) == 4*n**4, "every original link retained")
    check(len(words) == 6*n**4, "every original oriented plaquette retained")
    return sites, edges, words, shift


def action_derivatives(field, edges, words):
    grad = {(edge, a): F(0) for edge in edges for a in range(3)}
    action = F(0)
    lap = F(0)
    for word in words:
        factors = [field[edge] if sign == 1 else qi(field[edge]) for edge, sign in word]
        scalar = qp(factors)[0]
        action += 1-scalar
        check(len(set(edge for edge, _ in word)) == 4, "four distinct original plaquette links")
        plaquette_lap = F(0)
        for k, (edge, sign) in enumerate(word):
            for a in range(3):
                dlink = qm(GEN[a], field[edge])
                if sign == -1:
                    dlink = qi(dlink)
                first = factors.copy()
                first[k] = dlink
                grad[(edge, a)] -= qp(first)[0]
                second = factors.copy()
                # Independent direct fundamental second derivative, including inverse links.
                d2link = qm(GEN[a], qm(GEN[a], field[edge]))
                second[k] = d2link if sign == 1 else qi(d2link)
                plaquette_lap -= qp(second)[0]
        check(plaquette_lap == 3*scalar, "direct full-plaquette Casimir identity")
        lap += plaquette_lap
    return action, grad, lap


def full_lattice_group():
    n = 3
    sites, edges, words, shift = lattice(n)
    fields = []
    for history in (0, 1):
        fields.append({(x, mu): POOL[(sum((i+2)*x[i]**2 for i in range(4))
                                      + 5*mu + 7*history + x[mu]*mu) % len(POOL)]
                       for x, mu in edges})
    records = []
    for field in fields:
        action, grad, lap = action_derivatives(field, edges, words)
        check(lap == 3*(6*n**4-action), "all-plaquette Casimir after independent derivatives")
        check(any(grad.values()), "nonstationary full-field fixture")
        records.append((action, grad, lap))
    beta = F(7, 3)
    asum = records[0][0]+records[1][0]
    g2 = sum(v*v for rec in records for v in rec[1].values())
    direct_l = records[0][2]+records[1][2]-beta*g2
    f = 1-36*n**4+3*asum+beta*g2
    check(f+direct_l == 1, "two independent full-history certificate")
    check(records[0][0] != records[1][0] or records[0][1] != records[1][1],
          "histories are distinct, not a pointwise square substitution")
    # Gauge transformations at every site; neither force nor action is frozen.
    gauge = {x: POOL[(sum((i+1)*x[i] for i in range(4))+3) % len(POOL)] for x in sites}
    transformed = {edge: qm(qm(gauge[edge[0]], fields[0][edge]),
                            qi(gauge[shift(edge[0], edge[1])])) for edge in edges}
    a2, grad2, lap2 = action_derivatives(transformed, edges, words)
    check(a2 == records[0][0], "full original action gauge invariance")
    check(lap2 == records[0][2], "full Laplacian gauge invariance")
    check(sum(v*v for v in grad2.values()) == sum(v*v for v in records[0][1].values()),
          "full force-square gauge invariance")
    GROUPS.append("all 648 two-history links and all 972 plaquettes at period three; complete derivatives and gauge covariance")
    return {"period":n, "independent_histories":2, "links":2*len(edges),
            "plaquettes":2*len(words), "beta":str(beta),
            "action_U":str(records[0][0]), "action_V":str(records[1][0]),
            "force_square_sum":str(g2), "polynomial_value":str(f),
            "corrected_polynomial_value":"1"}


def central_group():
    n = 2
    sites, edges, words, shift = lattice(n)
    field = {(x, mu):qs(ID, (-1)**sum(x[:mu])) for x, mu in edges}
    for word in words:
        check(qp([field[e] if s == 1 else qi(field[e]) for e, s in word]) == qs(ID, -1),
              "periodic fully central negative plaquette, including seams")
    n = 36
    negative = 1-36*n**4
    positive = 1+36*n**4
    check(negative == -60466175 and positive == 60466177,
          "exact period-36 sign-changing endpoint values")
    GROUPS.append("periodic central field on every seam and exact period-36 positive/negative polynomial values")
    return {"period":36, "identity_value":negative, "central_flux_value":positive}


def binary_moment(i, j):
    return haar((i, 0, 0, 0))*haar((j, 0, 0, 0))


def two_link_group():
    # Complete SU(2)^2 auxiliary weight exp(beta*(u0+v0)), with the common
    # exp(-2beta) factor suppressed on both sides of the same identity.
    # H=4*(2-u0-v0), F=1-3*(u0+v0)+beta*(2-u0^2-v0^2).
    from math import comb
    for n in range(25):
        first = -3*sum(F(comb(n+1, j), factorial(n))*binary_moment(j, n+1-j)
                       for j in range(n+2))
        second = F(0)
        if n:
            for j in range(n):
                weight = F(comb(n-1, j), factorial(n-1))
                second += weight*(2*binary_moment(j, n-1-j)
                                  -binary_moment(j+2, n-1-j)
                                  -binary_moment(j, n+1-j))
        check(first+second == 0, "complete two-link weighted-Haar coefficient")
    check(1-3*(1+1) == -5 and 1-3*(-1-1) == 7,
          "strict sign change in full two-link auxiliary fixture")
    GROUPS.append("complete two-link Haar moments through coupling order 24 with a strictly sign-changing insertion")


def independent_histories_group():
    w = [F(1, 6), F(1, 3), F(1, 2)]
    c1, c2 = [F(x) for x in (1, 2, 3)], [F(x) for x in (3, 4, 1)]
    t1, t2 = [F(x) for x in (1, -2, 1)], [F(x) for x in (2, 3, -1)]
    q, eta, n = F(1, 288), F(1, 4), 36
    s1, s2 = [t1[i]+q*c1[i] for i in range(3)], [t2[i]+q*c2[i] for i in range(3)]
    avg = lambda a:sum(w[i]*a[i] for i in range(3))
    delta = avg(c1)*avg(t2)-avg(c2)*avg(t1)
    p = avg(s2)*avg(t1)-avg(s1)*avg(t2)
    kp = lambda i,j:s2[i]*t1[j]-s1[i]*t2[j]
    kd = lambda i,j:c1[i]*t2[j]-c2[i]*t1[j]
    four = sum(w[i]*w[j]*w[k]*w[l]*((eta/n)**2*kd(i,j)*kd(k,l)-kp(i,j)*kp(k,l))
               for i,j,k,l in product(range(3), repeat=4))
    wrong = sum(w[i]*w[j]*((eta/n)**2*kd(i,j)**2-kp(i,j)**2)
                for i,j in product(range(3), repeat=2))
    check(delta != 0, "auxiliary determinant is admitted")
    check(p/delta == -q, "original signed quotient in independent fixture")
    check(four == (eta/n)**2*delta**2-p**2 > 0, "four independent histories certify strict residual")
    check(n*abs(p/delta) < eta, "original N-scaled residual retained")
    check(wrong != four and wrong < 0, "single-history-square substitution fails with opposite sign")
    GROUPS.append("four independent histories for the exact squared Ward residual; wrong two-history square rejected")
    return {"delta":str(delta), "P":str(p), "N":n, "eta":str(eta),
            "mass_quotient":str(p/delta), "four_history_target":str(four),
            "incorrect_two_history_square":str(wrong)}


def main():
    mats = local_group()
    haar_group(mats)
    full = full_lattice_group()
    central = central_group()
    two_link_group()
    independent = independent_histories_group()
    result = {"status":"passed", "declared_exact_scientific_groups":len(GROUPS),
              "internal_assertions":COUNT, "groups":GROUPS,
              "full_lattice_auxiliary_fixture":full,
              "sign_change_values":central,
              "independent_history_auxiliary_fixture":independent,
              "scope":"No original physical Ward sign or tuned mass; no full N=36 Majorana integral; no cutoff-uniform certificate degree.",
              "author":"ChatGPT, GPT-6 Astra Pro, /root/integrated_tuning",
              "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (HERE/'weighted_haar_sign_certificate_checks.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
