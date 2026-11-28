#!/usr/bin/env python3
"""Distinct exact review of complete reference signs and certificate scope."""
from fractions import Fraction
from pathlib import Path
from collections import Counter
from itertools import product
from math import factorial
import importlib.util
import json
import sympy as sp


def main():
    root = Path("/workspace/scratch/b6160f8cb825")
    authored = root/"target4050-sign"
    spec = importlib.util.spec_from_file_location(
        "authored_interval_certificate",
        authored/"certify_complete_n36_reference.py")
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)

    # Derive the numerator from the SIX full original scalar sums.
    symbols = [sp.symbols(f"p{i} E{i} B{i} a{i} r{i} Dx{i} Dy{i} Dz{i}")
               for i in range(3)]
    tau1 = -sum(p*(E*Dx+B*r*Dy)
                for p,E,B,a,r,Dx,Dy,Dz in symbols)
    tau2 = sum(p*E*a*Dz for p,E,B,a,r,Dx,Dy,Dz in symbols)
    s1 = sum(p*(E-B)*Dx for p,E,B,a,r,Dx,Dy,Dz in symbols)
    s2 = -sum(p*(E+B)*a*Dz for p,E,B,a,r,Dx,Dy,Dz in symbols)
    reconstructed = sum(
        p_i*p_j*a_i*Dz_i
        *((B_i*E_j+E_i*B_j)*Dx_j+(E_i+B_i)*B_j*r_j*Dy_j)
        for p_i,E_i,B_i,a_i,r_i,Dx_i,Dy_i,Dz_i in symbols
        for p_j,E_j,B_j,a_j,r_j,Dx_j,Dy_j,Dz_j in symbols)
    assert sp.expand(s2*tau1-s1*tau2-reconstructed) == 0
    z,b,N,a,sh = sp.symbols("z b N a sh", nonzero=True)
    cosh_h=(z+1/z)/2
    sinh_h=(z-1/z)/2
    cosh_half_period=(z**3+z**-3)/2
    zero_weight=6/(N**4*b*cosh_half_period)
    direct_zero=4*zero_weight**2*a*sh**2*cosh_h*sinh_h
    claimed_zero=(144*a*sh**2/(N**8*b**2)
                  *z**-4*(1-z**-4)/(1+z**-6)**2)
    assert sp.factor(direct_zero-claimed_zero) == 0
    scalar_upper=Fraction(1,5000)-Fraction(2,2592)+Fraction(1,2592**2)
    assert scalar_upper == Fraction(-2399567,4199040000) < 0
    negative_sinh=(Fraction(2592,2591)-Fraction(2591,2592))/2
    positive_sinh=(Fraction(2593,2592)-Fraction(2592,2593))/2
    assert negative_sinh == Fraction(5183,13431744)
    assert positive_sinh == Fraction(5185,13442112)
    assert Fraction(1,3000) < negative_sinh < 1
    assert Fraction(1,3000) < positive_sinh < 1
    assert Fraction(200,199) < Fraction(101,100)
    tail=Fraction(10**6*2**52*30**64*factorial(64),9000**54)
    assert tail == Fraction(
        91833126111788287914534908983723875344794305129611264,
        15825516908968568900208107042004712639027275145053863525390625)
    assert 0 < tail < 1
    assert Fraction(144,3000**2*8) == Fraction(1,500000)
    assert Fraction(144,3000**2*32) == Fraction(1,2000000)
    assert 6*21000*2**13 < 2**31
    assert 2**13*2**31*2**8 == 2**52

    # Exhaustively reconstruct multiplicities from all original 36^3
    # labels, rather than trusting the authored orbit formula.
    direct_classes=Counter(
        tuple(sorted(min(j,36-j) for j in label))
        for label in product(range(36),repeat=3))
    classes, pi = original.full_mode_classes()
    authored_classes={entry[0]:entry[1] for entry in classes}
    authored_classes[(0,0,0)]=1
    assert dict(direct_classes) == authored_classes
    assert sum(direct_classes.values()) == 46656
    assert len(direct_classes) == 1330
    assert pi[1]-pi[0] < Fraction(1,1<<256)

    intervals=[
        (Fraction(-9,7),Fraction(-1,3)),
        (Fraction(-2,5),Fraction(7,11)),
        (Fraction(1,13),Fraction(5,3)),
        (Fraction(0),Fraction(0)),
    ]
    arithmetic_cases=0
    for (lo1,hi1),(lo2,hi2) in product(intervals,repeat=2):
        left=original.Interval(lo1,hi1)
        right=original.Interval(lo2,hi2)
        summed=left+right
        multiplied=left*right
        assert summed.lower_fraction() <= lo1+lo2
        assert summed.upper_fraction() >= hi1+hi2
        corners=[x*y for x,y in product((lo1,hi1),(lo2,hi2))]
        assert multiplied.lower_fraction() <= min(corners)
        assert multiplied.upper_fraction() >= max(corners)
        if not lo2 <= 0 <= hi2:
            divided=left/right
            quotients=[x/y for x,y in product((lo1,hi1),(lo2,hi2))]
            assert divided.lower_fraction() <= min(quotients)
            assert divided.upper_fraction() >= max(quotients)
        arithmetic_cases += 1
    try:
        original.Interval(1)/original.Interval(-1,1)
    except ZeroDivisionError:
        pass
    else:
        raise AssertionError("zero-containing denominator was not rejected")

    certificate=json.loads(
        (authored/"complete_n36_reference_certificate_256.json").read_text())
    boxes=certificate["boxes"]
    assert len(boxes)==256
    for j,box in enumerate(boxes):
        lo,hi=map(Fraction,box["mass_interval"])
        assert lo == Fraction(-1,2592)+Fraction(2*j,2592*256)
        assert hi == Fraction(-1,2592)+Fraction(2*(j+1),2592*256)
        for key in ("numerator","delta"):
            assert Fraction(box["bounds"][key][0]) > 0
        assert Fraction(box["bounds"]["mass"][0]) > Fraction(1,20000)
    minimum=min(Fraction(box["bounds"]["mass"][0]) for box in boxes)
    assert minimum == Fraction(102870545225592255984434411,10**30)
    assert minimum > Fraction(1,10000) > Fraction(1,20000)

    result={
        "reviewer":"ChatGPT, GPT-6 Astra Pro, /root/full_differential_4050",
        "input_commit":"a539cdbd386742764ec36ba1e963eb8bededdca7",
        "all_passed":True,
        "independent_review_groups":2,
        "groups":[
            "Original double-sum algebra, exact zero-mode144, and full threshold constants",
            "All46656 momentum labels, directed arithmetic corner enclosures, and exact continuous cap cover",
        ],
        "additional_primary_author_groups":0,
        "complete_classes":1330,
        "original_spatial_modes":46656,
        "directed_arithmetic_cases":arithmetic_cases,
        "mass_boxes":256,
        "minimum_certified_mass_lower_bound":str(minimum),
        "tail_at9000":str(tail),
        "full_interacting_physical_integral":False,
    }
    (Path(__file__).parent/"independent_reference_algebra_checks.json").write_text(
        json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
