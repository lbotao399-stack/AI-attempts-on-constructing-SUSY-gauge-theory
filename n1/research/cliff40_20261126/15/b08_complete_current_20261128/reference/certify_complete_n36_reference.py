#!/usr/bin/env python3
"""Directed rational enclosures of the complete inherited N=36 formula.

No floating-point arithmetic, momentum cutoff, selected spinor or physical
gauge integration. All 36**3 modes are counted with exact multiplicity.
"""
from fractions import Fraction
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import argparse, hashlib, json, math, time

BITS=256
UNIT=1<<BITS

class Interval:
    __slots__=('lo','hi')
    def __init__(self,lo,hi=None,raw=False):
        if raw:
            self.lo,self.hi=int(lo),int(hi)
        else:
            a=Fraction(lo); b=a if hi is None else Fraction(hi)
            self.lo=(a.numerator*UNIT)//a.denominator
            self.hi=-((-b.numerator*UNIT)//b.denominator)
        assert self.lo<=self.hi
    def __add__(self,other):
        other=coerce(other)
        return Interval(self.lo+other.lo,self.hi+other.hi,raw=True)
    __radd__=__add__
    def __neg__(self): return Interval(-self.hi,-self.lo,raw=True)
    def __sub__(self,other): return self+-coerce(other)
    def __rsub__(self,other): return coerce(other)+-self
    def __mul__(self,other):
        other=coerce(other)
        products=[a*b for a in (self.lo,self.hi) for b in (other.lo,other.hi)]
        return Interval(min(products)//UNIT,-((-max(products))//UNIT),raw=True)
    __rmul__=__mul__
    def __truediv__(self,other):
        other=coerce(other)
        if other.lo<=0<=other.hi: raise ZeroDivisionError('interval denominator includes zero')
        vals=[(a*UNIT,b) for a in (self.lo,self.hi) for b in (other.lo,other.hi)]
        return Interval(min(a//b for a,b in vals),max(-((-a)//b) for a,b in vals),raw=True)
    def __rtruediv__(self,other): return coerce(other)/self
    def __pow__(self,n):
        assert n>=0
        out=Interval(1); base=self
        while n:
            if n&1: out=out*base
            base=base*base; n//=2
        return out
    def lower_fraction(self): return Fraction(self.lo,UNIT)
    def upper_fraction(self): return Fraction(self.hi,UNIT)
    def bounds(self,den=10**30):
        return [str(Fraction((self.lo*den)//UNIT,den)),str(Fraction(-((-self.hi*den)//UNIT),den))]

def coerce(x): return x if isinstance(x,Interval) else Interval(x)

def arctan_inverse_bounds(q,terms=72):
    total=Fraction(0)
    for j in range(terms): total+=Fraction((-1)**j,(2*j+1)*q**(2*j+1))
    nxt=Fraction((-1)**terms,(2*terms+1)*q**(2*terms+1))
    return min(total,total+nxt),max(total,total+nxt)

def pi_bounds():
    a,b=arctan_inverse_bounds(5)
    c,d=arctan_inverse_bounds(239)
    return 16*a-4*d,16*b-4*c

def cosine_point_bounds(x,terms=44):
    x=Fraction(x);total=Fraction(1);term=Fraction(1)
    for j in range(1,terms):
        term *= -x*x/Fraction((2*j-1)*(2*j))
        total += term
    nxt=term*(-x*x/Fraction((2*terms-1)*(2*terms)))
    return min(total,total+nxt),max(total,total+nxt)

def cosines():
    pl,pu=pi_bounds()
    # Round outward before repeated rational powers; the wider dyadic
    # interval remains rigorous and avoids irrelevant denominator growth.
    pi_dyadic=Interval(pl,pu)
    pl_eval,pu_eval=pi_dyadic.lower_fraction(),pi_dyadic.upper_fraction()
    out=[]
    for j in range(19):
        if j==0:out.append(Interval(1));continue
        if j==9:out.append(Interval(0));continue
        if j==18:out.append(Interval(-1));continue
        k=min(j,18-j)
        lower=cosine_point_bounds(Fraction(k,18)*pu_eval)[0]
        upper=cosine_point_bounds(Fraction(k,18)*pl_eval)[1]
        out.append(Interval(lower,upper) if j<9 else Interval(-upper,-lower))
    return out,(pl,pu)

def chebyshev_at_point(x,kind,degree):
    seq=[Interval(1)]
    if degree==0:return seq
    seq.append(x if kind=='T' else 2*x)
    for j in range(2,degree+1):seq.append(2*x*seq[-1]-seq[-2])
    return seq

def chebyshev_range(x,kind,degree):
    assert x.lo>=UNIT
    lower=chebyshev_at_point(Interval(x.lo,x.lo,raw=True),kind,degree)
    upper=chebyshev_at_point(Interval(x.hi,x.hi,raw=True),kind,degree)
    return [Interval(a.lo,b.hi,raw=True) for a,b in zip(lower,upper)]

def full_mode_classes():
    cos,pi=cosines();classes=[];count=0
    for labels in combinations_with_replacement(range(19),3):
        multiplicity=math.factorial(3)
        for c in Counter(labels).values():multiplicity//=math.factorial(c)
        for k in labels:multiplicity*=1 if k in (0,18) else 2
        count+=multiplicity
        if labels==(0,0,0):continue
        c=[cos[j] for j in labels];w=sum(1-v for v in c)
        sin2=[1-v*v for v in c];ss=sum(sin2)
        h2=[(1+v)/2 for v in c]
        E=(w+2)*sum(h2[i]*sum(1-c[j] for j in range(3) if j!=i) for i in range(3))
        B=sum(h2[j]*sin2[i]+h2[i]*sin2[j] for i in range(3) for j in range(i+1,3))
        cb=1+w
        tb=chebyshev_range(cb,'T',18);ub=chebyshev_range(cb,'U',17)
        classes.append((labels,multiplicity,w,ss,E,B,cb,tb,ub))
    assert count==36**3 and len(classes)==1329
    return classes,pi

def evaluate(m,classes):
    sums={h:[Interval(0) for _ in range(6)] for h in (5,6,7)}
    for labels,mul,w,ss,E,B,cb,tb,ub in classes:
        b=1+m+w;cf=(b*b+1+ss)/(2*b)
        tf=chebyshev_range(cf,'T',18);uf=chebyshev_range(cf,'U',6)
        pref=3*mul/(36**3*b*(cb*cb-1)*ub[17]*tf[18])
        for h in (5,6,7):
            x=tb[h]*tf[h]
            az=(b-cf)*tb[h]*uf[h-1]
            ry=(cb*cb-1)*ub[h-1]*uf[h-1]
            vals=[-(E-B)*az,(E+B)*x+2*B*ry,E*x+B*ry,-E*az,-(E-B)*x,(E+B)*az]
            for j in range(6):sums[h][j]+=pref*vals[j]
    # Exact compact zero-spatial mode with both antiperiodic images.
    b=1+m
    for h in (5,6,7):
        t=18-h
        U=(b**(35-t)+b**(t-1))/(2*(b**36+1))
        scalar=(b**(35-t)-b**(t-1))/(2*(b**36+1))
        vals=[-12*scalar,36*U,24*U,-24*scalar,-12*U,36*scalar]
        for j in range(6):sums[h][j]+=vals[j]/36**4
    # The central physical difference increases t and therefore decreases h.
    c1,c2=sums[6][:2]
    tau1,tau2,s1,s2=[(sums[5][j]-sums[7][j])/2 for j in range(2,6)]
    delta=c1*tau2-c2*tau1
    numerator=s2*tau1-s1*tau2
    return {'c1':c1,'c2':c2,'tau1':tau1,'tau2':tau2,'s1':s1,'s2':s2,'delta':delta,'numerator':numerator,'mass':numerator/delta}

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--parts',type=int,default=64);parser.add_argument('--output',type=Path,required=True);args=parser.parse_args()
    if args.parts <= 0: parser.error('--parts must be a positive integer')
    started=time.monotonic();classes,pi=full_mode_classes();boxes=[]
    for j in range(args.parts):
        lo=Fraction(-1,2592)+Fraction(2*j,2592*args.parts)
        hi=Fraction(-1,2592)+Fraction(2*(j+1),2592*args.parts)
        values=evaluate(Interval(lo,hi),classes)
        box={'mass_interval':[str(lo),str(hi)],'bounds':{k:v.bounds() for k,v in values.items()},'positive_numerator':values['numerator'].lo>0,'positive_delta':values['delta'].lo>0,'ward_mass_above_1_over_20000':values['mass'].lower_fraction()>Fraction(1,20000)}
        boxes.append(box)
        print(json.dumps({'box':j,'of':args.parts,'mass':box['bounds']['mass'],'passed':box['ward_mass_above_1_over_20000']}),flush=True)
    result={'input_commit':'a539cdbd386742764ec36ba1e963eb8bededdca7','input_tree':'b35ef6f10718326a06236506beaf14146032525e','human_operator':'Li Botao','author':'ChatGPT, GPT-6 Astra Pro, /root/physical_sign_4050','scope':'Complete compact weak-coupling reference at N=36 over entire original mass cap; not the full positive-coupling physical integral','arithmetic':'Integer-only directed dyadic interval arithmetic, 256 fractional bits; exact rational alternating-series bounds for pi and cosine','spatial_modes':36**3,'nonzero_symmetric_classes':len(classes),'time_separations':[11,12,13],'mass_boxes':args.parts,'uniform_claim':'mathfrak m_{36,0}(m)>1/20000 for every |m|<=1/2592','pi_interval_width_below_2_to_minus_256':pi[1]-pi[0]<Fraction(1,1<<256),'all_boxes_pass':all(b['ward_mass_above_1_over_20000'] and b['positive_numerator'] and b['positive_delta'] for b in boxes),'boxes':boxes,'elapsed_seconds_observational_only':str(time.monotonic()-started)}
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    if not result['all_boxes_pass']:raise SystemExit('Certificate failed; no positivity conclusion')

if __name__=='__main__':main()
