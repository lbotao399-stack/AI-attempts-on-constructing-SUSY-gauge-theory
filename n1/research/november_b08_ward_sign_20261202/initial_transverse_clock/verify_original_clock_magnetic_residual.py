#!/usr/bin/env python3
"""Exact universal algebra for the full original-clock magnetic source.

No gauge law, spinor output, physical state, or transfer pair is
sampled away. Noncommutative words represent the complete operators.
The rational pair checks supplement, rather than replace, the
universal polynomial identities and bound.
"""
from __future__ import annotations
import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
import json
from pathlib import Path

ASSERTIONS = 0

def check(condition, label):
    global ASSERTIONS
    ASSERTIONS += 1
    if not condition:
        raise AssertionError(label)

# gamma_0 commutes with the transfer and the magnetic coefficients,
# has square I, and acts on the complete open output spinor.
# It is represented only by its algebraic parity, not diagonal slots.
def atom(word):
    return {(0, (word,)): Fraction(1)}

def clean(value):
    return {k: v for k, v in value.items() if v}

def add(*values):
    out = defaultdict(Fraction)
    for value in values:
        for key, coefficient in value.items():
            out[key] += coefficient
    return clean(out)

def scale(coefficient, value):
    return clean({key: coefficient*v for key, v in value.items()})

def gamma(value):
    return {(1-parity, word): value0 for (parity, word), value0 in value.items()}

def mul(left, right):
    out = defaultdict(Fraction)
    for (p, lw), a in left.items():
        for (q, rw), b in right.items():
            out[((p+q) % 2, lw+rw)] += a*b
    return clean(out)

T = atom("T")
CURVATURE = atom("complete_magnetic_curvature")
GLUINO = atom("complete_normalized_gluino")
SOURCE = mul(CURVATURE, GLUINO)

def comm(source):
    return add(mul(T, source), scale(-1, mul(source, T)))

def anti(source):
    return add(mul(T, source), mul(source, T))

def first(source):
    return add(scale(Fraction(1,4), anti(source)),
               scale(Fraction(-3,4), gamma(comm(source))))

def second(source):
    return add(scale(Fraction(-3,4), gamma(anti(source))),
               scale(Fraction(-1,4), comm(source)))

def original_heavy(source):
    return add(scale(Fraction(1,2), comm2(source)),
               scale(Fraction(-3,4), gamma(mul(mul(T, source), T))))

def comm2(source):
    T2 = mul(T,T)
    return add(mul(T2,source), scale(-1,mul(source,T2)))

def verify():
    check(anti(comm(SOURCE)) == comm2(SOURCE), "anticommutator-commutator")
    check(comm(anti(SOURCE)) == comm2(SOURCE), "commutator-anticommutator")
    check(add(anti(anti(SOURCE)),scale(-1,comm(comm(SOURCE)))) ==
          scale(4,mul(mul(T,SOURCE),T)), "double difference")
    check(second(first(SOURCE)) == original_heavy(SOURCE),
          "complete magnetic heavy factorization")
    curvature_difference = mul(comm(CURVATURE), GLUINO)
    product_rhs = add(mul(CURVATURE, first(GLUINO)),
                      scale(Fraction(1,4), curvature_difference),
                      scale(Fraction(-3,4), gamma(curvature_difference)))
    check(first(SOURCE) == product_rhs, "full magnetic product rule")
    check(mul(mul(T, second(first(SOURCE))),T) ==
          mul(mul(T,original_heavy(SOURCE)),T), "both original outer factors")

    # Distinct coherent orders are algebraically present.
    words = second(first(SOURCE))
    check((0,("T","T","complete_magnetic_curvature","complete_normalized_gluino"))
          in words, "left neighboring clock retained")
    check((0,("complete_magnetic_curvature","complete_normalized_gluino","T","T"))
          in words, "right neighboring clock retained")
    check((1,("T","complete_magnetic_curvature","complete_normalized_gluino","T"))
          in words, "centered gamma padding retained")

    # Universal scalar inequalities: r+s/2 <= 3M/2 and r/2+s <= 3M/2
    # have the exact nonnegative remainders below whenever 0<r,s<=M.
    for r in [Fraction(p,q) for p in range(1,9) for q in range(1,6)]:
        for s in [Fraction(1,7),Fraction(1,2),Fraction(1),Fraction(7,3)]:
            ceiling = max(r,s)
            plus = -Fraction(3,4)*(r+s)-Fraction(1,4)*(r-s)
            minus = Fraction(3,4)*(r+s)-Fraction(1,4)*(r-s)
            check(plus == -r-s/2, "complete + temporal multiplier")
            check(minus == r/2+s, "complete - temporal multiplier")
            check(Fraction(3,2)*ceiling-abs(plus)
                  == (ceiling-r)+(ceiling-s)/2,
                  "first exact nonnegative bound remainder")
            check(Fraction(3,2)*ceiling-abs(minus)
                  == (ceiling-r)/2+(ceiling-s),
                  "second exact nonnegative bound remainder")
            check(abs(plus)<=Fraction(3,2)*ceiling and
                  abs(minus)<=Fraction(3,2)*ceiling,
                  "positive reader weight multiplier bound")
    check(abs(-Fraction(3,4)*(1+1)-Fraction(1,4)*(1-1))
          == Fraction(3,2), "sharp complete multiplier endpoint")

    return {
        "status":"passed",
        "assertions":ASSERTIONS,
        "scope":"universal noncommutative full-spinor algebra and exact rational multiplier bounds",
        "physical_integral_evaluated":False,
        "prescribed_coupling_smallness_proved":False,
        "score_change_claimed":False,
        "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--source-cache",type=Path,required=True)
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    manifest=json.loads(Path(__file__).with_name(
        "original_clock_magnetic_sources.json").read_text())
    for source in manifest["sources"]:
        data=(args.source_cache/source["filename"]).read_bytes()
        check(len(data)==source["byte_length"],"immutable source byte length")
        check(hashlib.sha256(data).hexdigest()==source["sha256"],
              "immutable source SHA256")
        check(hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
              ==source["git_blob_sha1"],"immutable source Git blob")
    result=verify()
    result["immutable_sources"]=len(manifest["sources"])
    rendered=json.dumps(result,indent=2,sort_keys=True)+"\n"
    if args.output:
        args.output.write_text(rendered,encoding="utf-8")
    print(rendered,end="")

if __name__=="__main__":
    main()
