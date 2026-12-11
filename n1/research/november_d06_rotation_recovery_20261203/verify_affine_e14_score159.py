#!/usr/bin/env python3
"""Exact compact-IBP and fixed-incidence algebra, not simulation of the Wilson measure."""
import hashlib
import itertools
import random
import sys
from pathlib import Path

def blob(path):
    x = path.read_bytes()
    return hashlib.sha1(f"blob {len(x)}\0".encode() + x).hexdigest()

def add(*ps):
    out = {}
    for p in ps:
        for i, v in p.items():
            out[i] = out.get(i, 0) + v
    return {i:v for i,v in out.items() if v}

def scale(p, k):
    return {i: k * v for i, v in p.items() if k * v}

def mul(p, q):
    out = {}
    for i, a in p.items():
        for j, b in q.items():
            z = (i[0] + j[0], i[1] + j[1])
            out[z] = out.get(z, 0) + a*b
    return {i:v for i,v in out.items() if v}

def der(p, n):
    # Euler derivative on Laurent monomials: Haar integral is constant coefficient.
    return {i: i[n]*v for i,v in p.items() if i[n]*v}

def ave(p):
    return p.get((0,0), 0)

def main():
    scope = Path(sys.argv[1])
    prev = Path(sys.argv[2])
    e14 = Path(sys.argv[3])
    pins = {
        scope/"clip_entropy134.md": "910b34a068585baa255d1135b4571d86ac7204f4",
        scope/"marked_angular_flux150.md": "8c78149b5bbf8e5ce6f5f93d73200871c4cb854d",
        scope/"mask_gap154.md": "199289fca28db4431575d9f1cfdf02c29449ab5c",
        scope/"relative_dense_heat157.md": "c20b65dc98efb3ad37268d173e7770dd4aedcece",
        prev/"transported_heat_ward158.md": "3999db9b06897ba1766b2f9f4e16ce38a6bc39f0",
        e14: "c0622959cf28b586e86b71bf18abdea4ca146998",
    }
    for pin, expected in pins.items():
        assert blob(pin) == expected, pin
    rng = random.Random(159)
    checks = bad_sign_controls = 0
    for _ in range(18):
        u, v, j = (rng.randint(1, 4) for _ in range(3))
        w = {(0,0): 2*(u+v+j)+1, (1,0):u, (-1,0):u,
             (0,1):v, (0,-1):v, (1,-1):j, (-1,1):j}
        fields = [{(0,0):2, (0,1):1, (0,-1):1, (1,0):-1, (-1,0):-1},
                  {(0,0):-1, (1,0):2, (-1,0):2, (1,1):-1, (-1,-1):-1}]
        yf = [mul(w, f) for f in fields]
        d = add(*(add(scale(mul(fields[i],der(w,i)),2),mul(w,der(fields[i],i))) for i in range(2)))
        assert mul(w,d) == add(*(der(mul(w,yf[i]),i) for i in range(2)))
        assert ave(mul(w,d)) == 0
        yd = add(*(mul(yf[i],der(d,i)) for i in range(2)))
        power = {(0,0):1}
        for m in range(1,6):
            lhs = ave(mul(mul(w,power),mul(d,d)))
            rhs = -m*ave(mul(mul(w,power),yd))
            assert lhs == rhs
            bad_sign_controls += (lhs != -rhs)
            power = mul(power,d)
            checks += 1
    assert bad_sign_controls > 0
    incidence = 0
    for n in (2,3,4,6):
        sites = list(itertools.product(range(n), repeat=4))
        w = {x:rng.randint(0,13) for x in sites}
        norm2 = sum(v*v for v in w.values())
        for h in itertools.product(range(-1,2), repeat=4):
            assert sum(w[x]*w[tuple((a+b)%n for a,b in zip(x,h))] for x in sites) <= norm2
            incidence += 1
    print(f"PASS {len(pins)} immutable input pins; {checks} exact weighted compact integration identities; "
          f"{bad_sign_controls} wrong-sign controls; {incidence} four-dimensional translate-incidence checks")
if __name__ == "__main__":
    main()
