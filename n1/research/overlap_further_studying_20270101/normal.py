"""Odd normal variations at fixed covariant jet order, using exact rationals."""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import comb, factorial
import argparse
import json
from pathlib import Path
from zipfile import ZipFile

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

DIGEST = "3f07c8d2187bfb7dfee3be7db1d8a1a218f425bd72b9c6ea51739e8671893a63"
COLORS = "EHF"
BRACKET = {}
for x, y, z, v in [("H", "E", "E", 2), ("H", "F", "F", -2), ("E", "F", "H", 1)]:
    BRACKET[x, y, z] = v
    BRACKET[y, x, z] = -v


def read(raw):
    p = {}
    for term in raw:
        w = tuple((a["kind"], a["color"], *a["jet"]) for a in term["letters"])
        assert w not in p and signed(w) == (w, 1)
        p[w] = F(*term["coefficient"])
    return p


def signed(w):
    ghosts = [a for a in w if a[0] == "c"]
    if len(ghosts) != len(set(ghosts)):
        return (), 0
    return tuple(sorted(w)), (-1)**sum(x > y for i,x in enumerate(ghosts) for y in ghosts[i+1:])


def action(kind, out, param, source):
    if kind == "c":
        return BRACKET.get((param, source, out), 0)
    return -BRACKET.get((param, out, source), 0)


def vary(p):
    # t_i denotes the even two-fermion variation of the elementary c_i.
    # Component T_i(u,v) has u,v symmetrized covariant derivatives.
    ans = defaultdict(F)
    for w, coeff in p.items():
        sign = 1
        for j, (kind, color, r, t) in enumerate(w):
            if kind != "c":
                continue
            for name, count, x, y in [("T1",r,r-1,t), ("T2",t,r,t-1)]:
                if count:
                    key = (name, color, x, y), w[:j]+w[j+1:]
                    ans[key] += sign*coeff*F(count,r+t)
            sign = -sign
    return {w:c for w,c in ans.items() if c}


def gauge(p):
    # Chi is odd, so moving its jet to the far left cancels the odd
    # Leibniz sign. Store it separately from the remaining c letters.
    groups = {k:defaultdict(F) for k in ("global","connection_b","connection_c","slot_b","slot_c")}
    for w, coeff in p.items():
        for j, (kind, out, r, t) in enumerate(w):
            N = r+t
            for param, src in product(COLORS, repeat=2):
                factor = action(kind, out, param, src)
                if not factor:
                    continue
                for a,b in product(range(r+1),range(t+1)):
                    k = a+b
                    if kind == "c" and k == N:
                        continue
                    rest, sign = signed(w[:j]+((kind,src,r-a,t-b),)+w[j+1:])
                    if not sign:
                        continue
                    key = (param,a,b), rest
                    scale = coeff*factor*sign
                    if not k:
                        groups["global"][key] += scale
                        continue
                    # Elementary variation: first choose the physical
                    # gaugino slot, then distribute the other derivatives.
                    choices = F(0)
                    if kind == "b":
                        choices = F(comb(r,a)*comb(t,b))
                    else:
                        if r:
                            choices += F(r,N)*comb(r-1,a)*comb(t,b)
                        if t:
                            choices += F(t,N)*comb(r,a)*comb(t-1,b)
                    groups["slot_"+kind][key] += scale*choices
                    # Connection variation: symmetrize the D chi slot.
                    weight = F(N-k,N) if kind == "c" else F(1)
                    groups["connection_"+kind][key] -= scale*comb(r,a)*comb(t,b)*weight
    data = {name:{key:x for key,x in g.items() if x} for name,g in groups.items()}
    assert not data["global"]
    for kind in ("c", "b"):
        assert data["slot_"+kind] == {w:-v for w,v in data["connection_"+kind].items()}
    return data


def second_pure(p):
    """Coefficient of b_H^2 in M0, with ordinary Taylor coefficients."""
    out = defaultdict(F)
    for word, coeff in p.items():
        assert len(word) == 5 and all(a[0] == "c" for a in word)
        for i in range(5):
            for j in range(i, 5):
                tagged = tuple((int(k == i) + int(k == j), *u[1:])
                               for k, u in enumerate(word))
                sign = (-1)**sum(x > y for n, x in enumerate(tagged) for y in tagged[n+1:])
                out[tuple(sorted(tagged))] += sign * coeff
    return {w:v for w,v in out.items() if v}


def test_second(p, second):
    # Substitute independent deterministic rescalings of the odd jet generators.
    # After removing the order tags the signs must reproduce the expansion
    # of each multiaffine coefficient, including both off-diagonal slots.
    def a(u):
        _, color, r, t = u
        return F(1+COLORS.index(color)+2*r-3*t, 7)
    def b(u):
        _, color, r, t = u
        return F(2-COLORS.index(color)+r+5*t, 11)
    expected = {}
    for w, c in p.items():
        expected[w] = c*(sum(map(b,w)) + sum(a(x)*a(y) for i,x in enumerate(w) for y in w[i+1:]))
    actual = defaultdict(F)
    for w,c in second.items():
        original = tuple(("c", *u[1:]) for u in w)
        key, sg = signed(original)
        for u in w:
            if u[0]:
                c *= (a if u[0] == 1 else b)(u)
        actual[key] += sg*c
    assert actual == expected


def beta(m, n):
    return F(factorial(m-1)*factorial(n-1),factorial(m+n-1))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("root", type=Path)
    ap.add_argument("--export", type=Path, help="Optional output directory for the normal response tensors")
    a = ap.parse_args()
    if a.export:
        a.export.mkdir(exist_ok=True, parents=True)
    with ZipFile(a.root / "artifacts/nonperturbative-certificates.zip") as z:
        raw = z.read("rational_c4/C2_complete_exact.json")
        assert sha256(raw).hexdigest() == DIGEST
        src = json.loads(raw)["polynomials"]
    for name, count in [("x2",12),("partner_Nb1",597),("partner_Nb0",973)]:
        p = read(src[name])
        assert len(p) == count
        if name == "partner_Nb0":
            second = second_pure(p)
            assert len(second) == 15*len(p)
            test_second(p, second)
            raw2 = json.dumps([[str(c), w] for w,c in sorted(second.items())],separators=(",",":")).encode()
            if a.export:
                (a.export/"M0_second.json").write_bytes(raw2)
            print("M0 second response",len(second),"sha256",sha256(raw2).hexdigest())
        tensor = vary(p)
        groups = gauge(p)
        if name == "partner_Nb1":
            assert len(groups["connection_b"]) == 480 and len(groups["connection_c"]) == 1262
        out = json.dumps([[str(c), *w] for w,c in sorted(tensor.items())],separators=(",",":")).encode()
        if a.export:
            (a.export/(name+".json")).write_bytes(out)
        print(name, "normal terms",len(tensor),"connection b,c",
              len(groups["connection_b"]), len(groups["connection_c"]), "sha256",sha256(out).hexdigest())
    # Coefficient of P_L from the angular integrand in section 13,
    # in units pi^2/rho^4. The extra s in the radial measure is retained.
    result = F(16,9)*(51*beta(6,6)-463*beta(5,7))
    assert result == -F(3364,10395)
    assert result/16 == -F(841,41580)
    assert -F(7,48)*result-F(724901,27941760) == F(197929,9313920)
    # The incomplete beta integrals in projection.md are polynomials.
    # Check their derivative, their value at one and the finite part.
    poly = defaultdict(F)
    for a,b,weight in [(5,7,463),(6,6,-51)]:
        for i in range(b):
            poly[a+i] += F(16*weight*(-1)**i*comb(b-1,i),9*(a+i))
    assert sum(poly.values()) == -result
    for j in range(12):
        v = F(j,11)
        deriv = sum(n*c*v**(n-1) for n,c in poly.items())
        assert deriv == F(16,9)*v**4*(1-v)**5*(463-514*v)
    assert result*F(7,48) == -F(841,17820)
    assert F(197929,9313920)-F(841,17820) == -F(724901,27941760)
    print("finite-ball gauge compensator", -result, -result/16, result*F(7,48))
    print("projection coefficient",result,"log coefficient",result/16)


if __name__ == "__main__":
    main()
