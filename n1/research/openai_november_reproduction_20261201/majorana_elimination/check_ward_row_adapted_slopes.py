"""Directed original-current slope certificate, with row-adapted early clock data."""
from fractions import Fraction
from math import comb
from flint import arb, ctx
from check_ward_clock_strip import reference_rows

WEIGHTS = [[[13,-5774758],[17,121460077],[24,-2922261974],[28,12171770177]],[[13,-363101],[14,-3504615],[15,73467608],[16,-253159818],[18,768510119],[21,-3262705522],[24,11675352138],[27,-49061429547],[28,50062811199]],[[13,-306833],[14,2920836],[16,-36979969],[18,199782036],[21,-1044678544],[25,12045839962],[27,-49135944131],[28,47893496212]],[[13,1403145],[14,-32278035],[15,223174547],[16,-530217993],[18,1155863907],[21,-3980581763],[24,12864882028],[27,-50948781520],[28,51245733318]]]
WEIGHTS_WIDE = [[[13,-3189420],[17,101612321],[24,-2813242062],[28,12057932140]],[[13,-794481],[14,5005279],[15,24155728],[16,-155302410],[18,619376276],[21,-2965983717],[24,11163057487],[27,-48226844627],[28,49536202370]],[[13,-307812],[14,2927095],[16,-36997400],[18,199654596],[21,-1043233677],[25,12033540268],[27,-49105520468],[28,47873933457]],[[13,1403135],[14,-32278272],[15,223181858],[16,-530248637],[18,1155972652],[21,-3980991249],[24,12865880595],[27,-50950808089],[28,51247085881]]]
SCALE = 10**10
LENGTH = 68
L0 = 11
TARGET = 30

def bound(pairs, parity, subdivisions):
    p = [Fraction(0)] * (LENGTH+1)
    for j,n in pairs + [[TARGET,-SCALE]]:
        a = Fraction(-n, 2*SCALE)
        b = j - L0
        for k,c in ((b,a),(LENGTH-b,parity*a)):
            p[k-1] += c
            p[k+1] -= c
    initial = [sum(a * Fraction(comb(k,i),comb(LENGTH,i))
                   for i,a in enumerate(p[:k+1]) if a)
               for k in range(LENGTH+1)]
    # de Casteljau subdivision is exact and makes all bounds computable
    # without a floating search or a sample-grid assertion.
    leaves = list(zip([initial], [[Fraction(1)]*LENGTH+[Fraction(2)]]))
    for _ in range(subdivisions):
        nxt=[]
        def split(row):
            left,right=[row[0]],[row[-1]]
            while len(row)>1:
                row=[(a+b)/2 for a,b in zip(row,row[1:])]
                left.append(row[0]); right.append(row[-1])
            return [left,list(reversed(right))]
        for num,den in leaves:
            nxt.extend(zip(split(num),split(den)))
        leaves=nxt
    return max(abs(a)/b for nr,dr in leaves for a,b in zip(nr,dr))

def number(q):
    return arb(q.numerator)/q.denominator

def run(ref, weights, tolerance, subdivisions, lower_limit, upper_limit):
    D=ref[L0][1]+ref[L0][6]
    assert D>0
    intervals=[]
    for i,pairs in enumerate(weights):
        parity=(-1,1,-1,1)[i]
        mark=arb(1)/2 if i<2 else arb(13)/8
        kernel=bound(pairs,parity,subdivisions)
        err=number(kernel)*mark
        vals=[arb(n)/SCALE*(ref[j+1][i+2]-ref[j-1][i+2])/(2*D) for j,n in pairs]
        estimate=sum(vals)
        price=sum(abs(x) for x in vals)
        actual_compact=(ref[TARGET+1][i+2]-ref[TARGET-1][i+2])/(2*D)
        assert abs(estimate-actual_compact)<err
        radius=err+number(tolerance)*price
        intervals.append(((estimate-radius).lower(),(estimate+radius).upper()))
        print(i, number(kernel).str(14), estimate.str(14), radius.str(14))
    pos=[a*b for a in intervals[0] for b in intervals[3]]
    neg=[a*b for a in intervals[1] for b in intervals[2]]
    lower=min(x.lower() for x in pos)-max(x.upper() for x in neg)
    upper=max(x.upper() for x in pos)-min(x.lower() for x in neg)
    print(lower.str(14),upper.str(14))
    assert number(lower_limit) < lower and upper < number(upper_limit)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    ctx.prec=256
    ref=reference_rows(90)
    run(ref, WEIGHTS, Fraction(7,200), 7, Fraction(-1064,10**11), Fraction(-398,10**12))
    run(ref, WEIGHTS_WIDE, Fraction(1,25), 8, Fraction(-113,10**10), Fraction(-165,10**13))
