"""Fail-closed diagnostic for the fixed one-Schur/one-score worksheet (not validation of physics)."""
from fractions import Fraction as F
from pathlib import Path
import json,sys

TEMPLATE=Path(__file__).with_suffix(".json")

def f(x):
    return F(x)
def optional_mixed(d):
    n=d["numerators"]
    if any(v is None for v in n.values()): return None
    b,u,v,h,k=map(f,[n[x] for x in ("Z00","Z10_schur","Z01_score","Z11_product","Z11_direct_contact")])
    if b<=0: raise ValueError("nonpositive actual tagged normalizer")
    return (h+k)/b-u*v/b**2

def optional_q(d):
    c,g=d["budget"],d["gamma"]
    if any(v is None for v in g.values()) or any(c[k] is None for k in ("B","delta","tau_schur","zeta_score")): return None
    B,delta,t,z=map(f,[c[k] for k in ("B","delta","tau_schur","zeta_score")])
    if B<0 or B.denominator!=1 or min(delta,t,z)<=0 or min(map(f,g.values()))<0:
        raise ValueError("invalid budget")
    gt=f(g["00"])+t*f(g["10"])+z*f(g["01"])+t*z*f(g["11"])+f(g["all_higher_polydisc_weighted_remainder"])
    return 4*(2*B+1)**4*gt/delta

def selfcheck():
    with TEMPLATE.open() as fd: d=json.load(fd)
    assert optional_mixed(d) is None and optional_q(d) is None
    # Two equal-weight states: F=±1/8, S=∓1/8, each direct contact 1/8.
    n=d["numerators"]; n.update(Z00="2",Z10_schur="0",Z01_score="0",
                                Z11_product="-1/32",Z11_direct_contact="1/4")
    assert optional_mixed(d)==F(7,64)
    n["Z11_direct_contact"]="0"
    assert optional_mixed(d)==-F(1,64)
    d["budget"].update(B=0,delta="1",tau_schur="1",zeta_score="1")
    d["gamma"].update({"00":"1/16","10":"0","01":"0","11":"1/16"})
    assert optional_q(d) is None  # small displayed mixed sector is insufficient
    d["gamma"]["all_higher_polydisc_weighted_remainder"]="1/8"
    assert optional_q(d)==1
    print("PASS exact normalized response/contact controls, omitted-remainder blocked, q=1 rejected")

if __name__=="__main__":
    if "--self-test" in sys.argv:
        selfcheck()
    else:
        with (Path(sys.argv[1]) if len(sys.argv)>1 else TEMPLATE).open() as fd: d=json.load(fd)
        missing=[section+"."+k for section in ("case","numerators","checks","budget","gamma")
                 for k,v in d[section].items() if v is None]
        if not d["original_labels"]: missing+=["original_labels"]
        mixed,q=optional_mixed(d),optional_q(d)
        print(json.dumps({"status":"BLOCKED_UNFILLED" if missing else "FILLED_NOT_INDEPENDENTLY_VERIFIED",
                          "missing":missing,"point_mixed":str(mixed) if mixed is not None else None,
                          "q":str(q) if q is not None else None,"q_strictly_below_one":bool(q is not None and q<1)},indent=2))
