"""Replay certified spin planes, centered slopes and original two-history Ward products."""

import argparse
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
import hashlib
import lzma
from pathlib import Path

from replay_mass_curve import add, evaluate, minus, mul_const, parse_curve, records
from replay_orbits import exact_bounds
from replay_periods import cross, determinant
from replay_wide_root import RADIUS


def total(boxes):
    boxes = list(boxes)
    return sum((lo for lo,_ in boxes), F(0)), sum((hi for _,hi in boxes), F(0))


def ratio(left, right):
    if right[0] <= 0 <= right[1]:
        raise ArithmeticError("ratio denominator contains zero")
    return cross(left, (1/right[1],1/right[0]))


def overlap(left, right):
    a, b = max(left[0],right[0]), min(left[1],right[1])
    assert a<=b
    return a,b


def read(path, partial):
    data=path.read_bytes()
    content=(lzma.decompress(data) if path.suffix==".xz" else data).decode()
    groups=content.split("field ")
    assert not groups[0]
    results={}
    for record in groups[1:]:
        header,*lines=record.splitlines()
        n,seed,hot,sweeps,mass,beta=header.split()
        assert (int(n),int(seed),int(hot),int(sweeps))==(36,30003601,1,48)
        assert float(mass)==1/2592 and 14<float(beta)<15
        if not lines[-1].startswith("row "+mass+" 2 "):
            assert partial and record==groups[-1]
            break
        assert lines[0].startswith("time_origin ")
        origin=int(lines[0].split()[1])
        assert origin==len(results)
        assert len([line for line in lines if line.startswith("plane_solve ")])==4
        assert len([line for line in lines if line.startswith("cert_residual ")])==4
        planes={}
        for line in lines:
            if not line.startswith("cert_plane_gram "):
                continue
            _,m,shift,sign,sink,source,*raw=line.split()
            assert m==mass and len(raw)==4
            key=int(shift),int(sign),sink,source
            assert key not in planes
            lo,hi,il,ih=(F(float.fromhex(v)) for v in raw)
            assert lo<=hi and il<=0<=ih
            planes[key]=(lo,hi)
        assert set(planes)=={(j,s,x,y) for j in (-1,0,1) for s in (-1,1) for x in "EB" for y in "EB"}
        rows=exact_bounds(lines)
        rebuilt=raw_rows(planes)
        for channel,row in enumerate(rows):
            for spin in (0,1):
                overlap(rebuilt[channel][spin],row[2*spin:2*spin+2])
        results[origin]=planes,rows
    assert 0<len(results)<=36 and (partial or len(results)==36)
    return results


def raw_rows(planes):
    def sink(j,sign,group):
        return add(planes[j,sign,group,"E"],planes[j,sign,group,"B"])
    spin_rows={}
    for sign in (-1,1):
        p=add(sink(0,sign,"E"),sink(0,sign,"B"))
        tau=minus(sink(1,sign,"E"),sink(-1,sign,"E"))
        s=minus(minus(sink(1,sign,"B"),sink(-1,sign,"B")),tau)
        spin_rows[sign]=(p,tau,s)
    return {
        0:(minus(spin_rows[1][0],spin_rows[-1][0]),add(spin_rows[1][0],spin_rows[-1][0])),
        **{channel:(mul_const(add(spin_rows[1][channel],spin_rows[-1][channel]),F(1,2)),
                    mul_const(minus(spin_rows[1][channel],spin_rows[-1][channel]),F(1,2)))
           for channel in (1,2)}
    }


def compare_cluster_origin(rows):
    archive = Path(__file__).with_name("wide_mass_curves.xz")
    matched = 0
    for _,record in records(archive,False):
        key = tuple(map(int,record.splitlines()[0].split()[1:6]))
        if key != (36,30003601,1,48,0):
            continue
        _,curve = parse_curve(record,radius=RADIUS)
        mass = F(1,2592)/RADIUS
        for j,remote in enumerate(evaluate(curve,(mass,mass))):
            overlap(remote,rows[j//2][2*(j%2):2*(j%2)+2])
        matched += 1
    assert matched == 1


def analyze(results, tube=False, center_price=None, mass_width=F(0)):
    origins=len(results)
    def mean(boxes):
        return mul_const(total(boxes),F(1,origins))
    planes={key:mean(data[0][key] for data in results.values())
            for key in results[0][0]}
    # Half of four leaf vectors per plane, three blades, and two projected spins.
    # The numerical certificate encloses the normalized dyadic field. Uniform
    # chord-open perturbations of radius 2^-88 change each real entry by this.
    error = F(1, 2**88) * (576*2592 + 1152*2592**2) if tube else F(0)
    if center_price is not None:
        # The directed plane amplitude is at most 72/m, including on all lifts.
        # A closed surface loses at most four link chords per face on the tube.
        assert center_price - 4*F(1,2**88) > F(1,2)
        n = 36
        q = F(80, n**4)
        component_sum = 4*n**4*(q/80)**6 + F(6*n**4,800)*q**10/(1-q)
        probability = component_sum/(1-component_sum)
        assert probability < F(3,10**31)
        error += 2*72*2592*probability
    if mass_width:
        # Bound the inverse difference fiberwise, before averaging at the new mass.
        endpoint = F(1,2592)
        error += 72*mass_width/(endpoint*(endpoint-mass_width))
    planes = {key: (lo-error, hi+error) for key,(lo,hi) in planes.items()}
    rows=raw_rows(planes)
    for channel in range(3):
        both = []
        for spin in (0,1):
            lo,hi = mean(data[1][channel][2*spin:2*spin+2] for data in results.values())
            both.extend(overlap(rows[channel][spin],(lo-16*error,hi+16*error)))
        rows[channel] = tuple(both)
    outputs={}
    spin_data={}
    for sigma in (1,-1):
        label="+" if sigma>0 else "-"
        p=lambda j:total(planes[j,sigma,x,y] for x in "EB" for y in "EB")
        difference=lambda j:minus(planes[j,sigma,"E","E"],planes[j,sigma,"B","B"])
        antisymmetric=lambda j:minus(planes[j,sigma,"E","B"],planes[j,sigma,"B","E"])
        derivative=lambda read:mul_const(minus(read(1),read(-1)),F(1,2))
        dp,df,da=(derivative(read) for read in (p,difference,antisymmetric))
        spin_data[sigma]=p(0),dp,df,da
        for group in "EB":
            outputs[label+group+group]=planes[0,sigma,group,group]
        outputs[label+" EE-BB"]=difference(0)
        outputs[label+" differentiated full"]=dp
        outputs[label+" differentiated EE-BB"]=df
        outputs[label+" differentiated EB-BE"]=da
        if dp[0]>0 or dp[1]<0:
            outputs[label+" diagonal slope ratio"]=ratio(df,dp)
            outputs[label+" ordered slope ratio"]=ratio(add(df,da),dp)
    p,dp,df,da=spin_data[1]
    q,dq,other_f,other_a=spin_data[-1]
    ordinary_P=mul_const(determinant(rows[2],rows[1]),-1)
    ordinary_den=determinant(rows[0],rows[1])
    # Reversing both marked endpoints preserves the set of origins only on the
    # complete translation orbit. A running prefix has just its ordered result.
    for reflection in ((False,True) if origins==36 else (False,)):
        left=df if reflection else add(df,da)
        right=other_f if reflection else add(other_f,other_a)
        num=minus(cross(dp,right),cross(dq,left))
        den=mul_const(add(cross(p,add(dq,right)),cross(q,add(dp,left))),-1)
        label="reflected" if reflection else "original"
        outputs[label+" numerator"]=num if reflection else overlap(num,ordinary_P)
        outputs[label+" determinant"]=den if reflection else overlap(den,ordinary_den)
        denominator = outputs[label+" determinant"]
        if denominator[1]<0 or denominator[0]>0:
            outputs[label+" quotient"] = ratio(outputs[label+" numerator"],denominator)
    if origins==36:
        p0 = outputs["original numerator"]
        midpoint = outputs["reflected numerator"]
        if p0[1]<0<midpoint[0]:
            fraction = (-p0[1]/(2*(midpoint[1]-p0[1])),
                        -p0[0]/(2*(midpoint[0]-p0[0])))
            d0 = outputs["original determinant"]
            dhalf = outputs["reflected determinant"]
            mixtures = [(1-2*r)*first+2*r*second for r in fraction
                        for first in d0 for second in dhalf]
            outputs["reflected-history fraction at zero"] = fraction
            outputs["determinant at reflection zero"] = min(mixtures),max(mixtures)
    return outputs


def outward(box):
    def rounded(value,direction):
        with localcontext() as ctx:
            ctx.prec=9
            ctx.rounding=direction
            return Decimal(value.numerator)/Decimal(value.denominator)
    return f"[{rounded(box[0],ROUND_FLOOR)}, {rounded(box[1],ROUND_CEILING)}]"


def check_orbit_outputs(values):
    for key,lower,upper in (
        ("original numerator","-3.4785e-12","-3.4299e-12"),
        ("original determinant","-6.2279e-12","-6.1456e-12"),
        ("reflected numerator","2.0525e-12","2.1461e-12"),
        ("reflected determinant","-2.6235e-12","-2.4458e-12"),
        ("reflected-history fraction at zero","0.30756683","0.31445252"),
        ("determinant at reflection zero","-4.01070e-12","-3.81883e-12"),
    ):
        lo,hi=values[key]
        assert F(lower)<lo<=hi<F(upper),key


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    parser.add_argument("--partial",action="store_true",help="inspect the complete prefix of a running local orbit")
    parser.add_argument("--tube",action="store_true",help="enclose the translation-invariant open tube of chord radius 2^-88")
    parser.add_argument("--center-receipt",type=Path,
                        help="also sum all fundamental lifts of the hot period-36 field")
    parser.add_argument("--mass-band", action="store_true",
                        help="enclose the center-saturated tube for 1/2592-2^-54 <= m <= 1/2592")
    args=parser.parse_args()
    if args.mass_band and not (args.center_receipt and args.tube):
        parser.error("--mass-band requires --tube and --center-receipt")
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    results=read(args.archive,args.partial)
    compare_cluster_origin(results[0][1])
    print(f"{len(results)} certified time origins")
    if args.tube and len(results)!=36:
        parser.error("--tube needs every time origin")
    price = None
    if args.center_receipt is not None:
        if len(results)!=36:
            parser.error("--center-receipt needs every time origin")
        report = args.center_receipt.read_bytes()
        assert hashlib.sha256(report).hexdigest() == "2eb4a176c6da9baaa906f99ad8e075c75dd75710e5ac567e4783c9b44d901d49"
        orbit = args.archive.read_bytes()
        if args.archive.suffix == ".xz":
            orbit = lzma.decompress(orbit)
        assert hashlib.sha256(orbit).hexdigest() == "9ac5242f38d236c7d956f09df9e3536d12b966e9008cb3dcedc551c945c7087c"
        receipt = report.decode("ascii").splitlines()
        assert receipt[0] == "links_sha256 6accf78f11fd4186aa4b76fc030b407fb23ba8e73fd41f020b4dd7203a5e5b29"
        assert receipt[-1].split() == ["surface_transfer","32","0x1.05fc483d5c72bp-1"]
        price = F(float.fromhex(receipt[-1].split()[2]))
    values = analyze(results,args.tube,price,F(1,2**54) if args.mass_band else F(0))
    if args.mass_band:
        for key, lower, upper in (
            ("original numerator", "-4.57849", "-2.38282"),
            ("original determinant", "-7.99314", "-4.48601"),
            ("reflected numerator", "1.38407", "2.81448"),
            ("reflected determinant", "-3.93230", "-1.17754"),
        ):
            lo, hi = values[key]
            assert F(lower) < 10**12*lo <= 10**12*hi < F(upper), key
    elif len(results)==36:
        check_orbit_outputs(values)
    for label,box in values.items():
        print(label,outward(box))
