"""Exact receiver arithmetic, sector routing, and source pin verification; no native T execution."""
from fractions import Fraction as F
from math import factorial
from hashlib import sha256
from pathlib import Path
from itertools import product
import argparse, json, re
PINS={"CANCEL.md":"75b784f8b76ddeeb20dec7f4333c6eb7ac915e3def3e30fda338f85f135c4341",
      "physical.md":"aa2a8bceea2a7e4cd742820abcd86bb15d84f74126b8be89b7c3e31b9524c53a",
      "current.md":"4b5a941cc7548e8b244b2679e7d980d17f0ef4074dd65ede4ad51128a52b771e",
      "TRACE.md":"75b17fb6ece7c538364924063bcb510d5f6f96461d629b7372589bbbf5fb4107"}
MASS_CAP=F(1,20155392)
V=36**4
n=76
CHARACTER_TAIL=F(7,2)*32*6*V*(2**40*(1200*V+1))*2**25*n*(n+1)**2*F(4**n,factorial(n+1))
NATIVE_U_CAP=7884864
THRESHOLD=F(25,10**9)
N=36
def refuse(msg): raise ValueError(msg)
def qnum(x):
    if not isinstance(x,str) or len(x)>4096 or not re.fullmatch(r'(?:-?\d+)(?:/\d+)?',x):
        refuse("exact signed rational string required")
    return F(x)
def nonneg(x):
    v=qnum(x)
    if v<0: refuse("negative residual/upper bound")
    return v
def pin(directory):
    for n,h in PINS.items():
        p=Path(directory)/n
        if not p.is_file() or sha256(p.read_bytes()).hexdigest()!=h:
            refuse("closed: source and cutoff identity mismatch at "+n)
def route(q):
    if len(q)!=3 or any(type(x) is not int or x not in (0,1) for x in q):
        refuse("bad center character")
    return next((j for j,z in enumerate(q) if z),None)
def edge_charge(odd_edges):
    """Compute native center character, verifying necessary Gauss parity."""
    parity={}
    sheet=[0,0,0]
    seen=set()
    for x,a in odd_edges:
        if len(x)!=3 or any(type(z) is not int or not 0<=z<N for z in x) or not isinstance(a,int) or not 0<=a<3:
            refuse("bad native link")
        if (x,a) in seen: refuse("duplicate oriented link label")
        seen.add((x,a))
        y=list(x); y[a]=(y[a]+1)%N; y=tuple(y)
        for v in (x,y): parity[v]=parity.get(v,0)^1
        if x[a]==N-1: sheet[a]^=1
    if any(parity.values()): refuse("Gauss center imbalance")
    return tuple(sheet)
def assess(r):
    # Input is a mathematical upper-bound proposal; this process trusts no residual claims.
    if r["schema"]!="b08_n36_gram_bound_L75_inputs_v1" or r["scope"]!="CONDITIONAL_BOUND_INPUTS_ONLY":
        refuse("no native approval or synthetic-to-physical promotion")
    if r["native"]!=dict(N=36,betaW="8",spatial="periodic-no-screw",time="AP",
      L=75,dictionary="physical.md:eq14+current.md:original-adjoint",source="chi-k0-spin4-two-orders"):
        refuse("native shape/source identity mismatch")
    m=qnum(r["mass"])
    if abs(m)>MASS_CAP: refuse("mass outside signed native cap")
    z=qnum(r["z75_lo"]); theta=qnum(r["theta75_hi"])
    if z<=0 or theta<=0: refuse("denominator/scale pole or sign unknown")
    ull=min(NATIVE_U_CAP, nonneg(r.get("uPhi_hi_physical",str(NATIVE_U_CAP)))); rows=r["branches"]
    if sorted(r0["branch"] for r0 in rows)!=[0,1,2]:
        refuse("orthogonal branch list must be complete and unique")
    squares=F()
    for b in rows:
        if sorted((z0["spin"],z0["order"]) for z0 in b["rows"])!=list(product(range(4),range(2))):
            refuse("missing/duplicate full source spin and physical time orders")
        for c in b["rows"]:
            if tuple(map(len,[c["trunk"],c["left"],c["right"]]))!=(14,2,2):
                refuse("must use original 10+4 trunk and both two-action curvature tails")
            h=nonneg(c["half_difference_norm_hi"])
            trunk=nonneg(c["seed_resid"])+sum(map(nonneg,c["trunk"]))
            residual=trunk+sum(map(nonneg,c["left"]+c["right"]))/2+nonneg(c["combine_resid"])
            squares+=(h+residual)**2
    delta_cut=theta**32*squares/z
    delta=delta_cut+CHARACTER_TAIL
    d2=2*ull*delta
    return dict(status="CONDITIONAL_PASS_ONLY" if d2<THRESHOLD**2 else "CONDITIONAL_FAIL",
      native_certified=False,delta_cut_hi=str(delta_cut),delta_physical_hi=str(delta),derivative_abs_sq_hi=str(d2),
      Z_lower_used=str(z),ward_D_certified=False)
def toy():
    def wind(a):
        for i in range(N):
            x=[0,0,0]; x[a]=i
            yield tuple(x),a
    for q in product(range(2),repeat=3):
        assert edge_charge([e for a in range(3) if q[a] for e in wind(a)])==q
        assert route(q)==next((i for i,v in enumerate(q) if v),None)
    try: edge_charge([((0,0,0),0)])
    except ValueError: pass
    else: raise AssertionError
    row=lambda s,t:dict(spin=s,order=t,half_difference_norm_hi="0",seed_resid="0",trunk=["0"]*14,left=["0"]*2,right=["0"]*2,combine_resid="0")
    bs=[dict(branch=i, rows=[row(s,t) for s,t in product(range(4),range(2))]) for i in range(3)]
    bs[2]["rows"][7].update(half_difference_norm_hi="1/200000000000",seed_resid="1/1000000000000")
    p=dict(schema="b08_n36_gram_bound_L75_inputs_v1",scope="CONDITIONAL_BOUND_INPUTS_ONLY",mass="0", z75_lo="1",theta75_hi="1",
        branches=bs,native=dict(N=36,betaW="8",spatial="periodic-no-screw",time="AP",L=75,
        dictionary="physical.md:eq14+current.md:original-adjoint",source="chi-k0-spin4-two-orders"))
    assert assess(p)["status"]=="CONDITIONAL_PASS_ONLY"
    for key,val in (("z75_lo","0"),("theta75_hi","-1"),("mass","-1/20155391"),("scope","NATIVE_PASS")):
        try: assess(dict(p,**{key:val}))
        except ValueError: pass
        else: raise AssertionError
    q=dict(p,branches=[bs[0],bs[1],bs[1]])
    try: assess(q)
    except ValueError: pass
    else: raise AssertionError
    return dict(test_scope="arithmetic_and_actual_N36_topology_only", **assess(p))
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--pins",required=True);a.add_argument("input",nargs="?");ns=a.parse_args()
    pin(ns.pins)
    print(json.dumps(toy() if not ns.input else assess(json.loads(Path(ns.input).read_text())),indent=2))
