"""Evaluate the positive-endpoint transfer filter on certified all-time field rows."""

import argparse
from fractions import Fraction as F
import lzma
from math import prod
from pathlib import Path

from replay_mass_curve import add, mul_const
from replay_periods import cross
from replay_plane_orbit import outward, ratio, total


def coefficients(sign, sheets):
    """Match the first four transfer-energy Taylor coefficients at E=log(1+m)."""
    a = F(2593,2592)
    h = (a-1/a)/2
    kappa = (a*a+2*a-1)/(4*a*a*h)
    dm = (F(1,2)+kappa/a)/(2*h)
    cubic = (F(1,2) if sign==1 else F(1,10))-dm-kappa+2*kappa*kappa
    moments = [0,-1,-2*kappa,-6*(cubic+kappa-F(1,3))]
    weights = {}
    for j in sheets:
        x,y,z = (v for v in sheets if v!=j)
        numerator = [-x*y*z,x*y+x*z+y*z,-(x+y+z),1]
        weights[j] = a**j*sum(v*m for v,m in zip(numerator,moments))/(2*h*prod(j-i for i in sheets if i!=j))
    return weights


def filtered(planes, time, sign, sheets):
    dominant, smaller = ("B","E") if sign==1 else ("E","B")
    q = coefficients(sign,sheets)
    # Combine each repeated interval before multiplying it by a signed coefficient.
    square = {}
    for i,b in q.items():
        for j,c in q.items():
            square[i+j] = square.get(i+j,0)+b*c
    mixed = [mul_const(add(planes[time+j,sign,dominant,smaller],
                           planes[time+j,sign,smaller,dominant]),-c) for j,c in q.items()]
    diagonal = [mul_const(planes[time+j,sign,dominant,dominant],c) for j,c in square.items()]
    return total([planes[time,sign,smaller,smaller],*mixed,*diagonal]), planes[time,sign,dominant,dominant]


def read(path):
    open_file = lzma.open if path.suffix==".xz" else open
    with open_file(path,"rt") as stream:
        header = None
        for line in stream:
            fields = line.split()
            if not fields:
                continue
            if fields[0]=="field":
                if header is not None:
                    raise ValueError("Incomplete field before next header")
                n,seed,hot,sweep = map(int,fields[1:5])
                mass = fields[5]
                if float(mass)!=float(F(1,2592)):
                    raise ValueError("Filter requires the exact positive-endpoint certificate")
                header = n,seed,hot,sweep
                origin = 0
                planes = {}
            elif fields[0]=="time_origin" and header is not None:
                origin = int(fields[1])
            elif fields[0]=="cert_plane_gram" and header is not None:
                _,m,shift,sign,sink,src,*raw = fields
                key = n//3+int(shift),int(sign),sink,src
                lo,hi,imag_lo,imag_hi = (F(float.fromhex(v)) for v in raw)
                if m!=mass or key in planes or lo>hi or not imag_lo<=0<=imag_hi:
                    raise ValueError("Invalid certified plane row")
                planes[key] = lo,hi
            elif fields[0]=="row" and fields[2]=="2" and header is not None:
                keys = {(t,s,x,y) for t in range(n) for s in (-1,1) for x in "EB" for y in "EB"}
                if set(planes)!=keys:
                    raise ValueError("Expected certified WARD_PLANE_GRAM=all output")
                yield (*header,origin),planes
                header = None
        if header is not None:
            raise ValueError("Incomplete field at end of input")


def format_ratio(left,right):
    return "denominator contains zero" if right[0]<=0<=right[1] else outward(ratio(left,right))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows",type=Path)
    parser.add_argument("--time",type=int,help="default floor(N/3)")
    parser.add_argument("--sheets",type=int,nargs=4,default=(0,1,2,3),help="four source time translations")
    args = parser.parse_args()
    sheets = tuple(args.sheets)
    if not sheets[0]<sheets[1]<sheets[2]<sheets[3]:
        parser.error("sheets must be four increasing integers")
    count = 0
    for (n,seed,hot,sweep,origin),planes in read(args.rows):
        u = n//3 if args.time is None else args.time
        if u+2*min(0,sheets[0])<3 or u+1+2*max(0,sheets[-1])>n-3:
            raise ValueError("Both filter stencils must lie in [3,N-3]")
        print(f"N={n} seed={seed} hot={hot} sweep={sweep} origin={origin} u={u}")
        for sign in (1,-1):
            r,g = filtered(planes,u,sign,sheets)
            r1,g1 = filtered(planes,u+1,sign,sheets)
            print(f"spin {sign:+} R(u) {outward(r)}  G11(u) {outward(g)}")
            print(f"spin {sign:+} R(u)/G11(u) {format_ratio(r,g)}")
            print(f"spin {sign:+} R(u+1)G11(u)/[R(u)G11(u+1)] {format_ratio(cross(r1,g),cross(r,g1))}")
        count += 1
    if count==0:
        raise ValueError("No complete endpoint field records")


if __name__=="__main__":
    main()
