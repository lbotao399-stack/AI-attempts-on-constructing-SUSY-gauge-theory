"""Certified rational enclosure of the original PR81 leading bare Ward root."""
import argparse,sys
from pathlib import Path
from fractions import Fraction as Q
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ward_finite_tree_interval import iv, contractions, evaluate

DEN=10**18
LO=Q(-265248771531794,DEN)
HI=Q(-265248771531789,DEN)

def as_interval(r):
    return iv.mpf(r.numerator)/r.denominator

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--endpoint",choices=("lower","upper","both"),default="both")
    p.add_argument("--check-strip",action="store_true")
    p.add_argument("--refine",action="store_true",help="refine by an outward interval mean-value step")
    args=p.parse_args()
    iv.dps=31
    tr=contractions()
    assert -Q(1,2592)<LO<HI<0 and HI-LO==Q(5,DEN)
    rows={}
    for name,m in (("lower",LO),("upper",HI)):
        if args.endpoint not in (name,"both"):continue
        D,H,_=evaluate(42,as_interval(m),tr)
        print(name,"m",m,"D*",D,"H*",H,"F",H/(42*D),flush=True)
        assert D.a>7950
        if name=="lower": assert H.b < -iv.mpf(1)/10**13
        else: assert H.a > iv.mpf(1)/10**13
        rows[name]=H
    if args.check_strip:
        from ward_N42_mass_slope_interval import Jet,channel_jets
        ch,_,_=channel_jets(42,Jet(iv.mpf([-1,0])/2592,1),tr)
        cap=sum(abs(x.x).b for x in ch[2:])
        print("Leading H four-factor absolute cap:",cap,flush=True)
        assert cap<213
    if args.refine:
        from ward_N42_mass_slope_interval import Jet,channel_jets
        assert len(rows)==2
        j=Jet(iv.mpf([as_interval(LO).a,as_interval(HI).b]),1)
        _,_,hjet=channel_jets(42,j,tr)
        assert hjet.d.a>290000
        corrected=as_interval(LO)-rows["lower"]/hjet.d
        lc=Q(-265248771531793486119466621,10**30)
        uc=Q(-265248771531793486119466619,10**30)
        assert corrected.a>as_interval(lc).b and corrected.b<as_interval(uc).a
        print("Local slope",hjet.d,"outward mean-value refined root",corrected,flush=True)
        print("Trimmed exact rational enclosure",lc,uc,"width",uc-lc,flush=True)
    e=Q(204,99999)
    displacement=(213*e+2*e*e)/290000
    assert displacement<Q(3,2*10**6)
    print("Actual root displacement at named threshold <=",displacement)
    print("Exact leading bracket width:",HI-LO)
    print("N^4 times mass bracket:",LO*42**4,HI*42**4)
if __name__=="__main__": main()
