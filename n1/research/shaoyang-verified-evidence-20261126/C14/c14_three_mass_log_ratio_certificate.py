from fractions import Fraction as F

def enclose(t0,L,R):
    lm,um=L; lp,up=R
    if not (lm<=um and lp<=up and lm<=up):
        raise ValueError('incompatible outward chord bounds')
    cap=6/(1-t0)
    result=(max(F(0),cap-up),min(cap,cap-lm))
    if result[0]>result[1]:
        raise ValueError('incompatible original source cap')
    return result

count=0
for t0 in [F(1,10000),F(2,10000),F(3,10000)]:
    for hm,hp in [(F(1,20000),F(1,40000)),(F(1,40000),F(1,60000))]:
        for a in [F(1,10),F(2),F(4)]:
            for b in [F(0),F(1),F(2)]:
                U=lambda t: a*t+b*t*t+3*t**4
                exact=6/(1-t0)-(a+2*b*t0+12*t0**3)
                L=(U(t0)-U(t0-hm))/hm; R=(U(t0+hp)-U(t0))/hp
                for em,ep in [(F(0),F(0)),(F(1,40000),F(1,50000)),(F(1,400),F(1,250))]:
                    lo,hi=enclose(t0,(L-em,L+em),(R-ep,R+ep))
                    assert lo<=exact<=hi and hi-lo<=R-L+em+ep
                    count+=1
for L,R in [((F(3),F(4)),(F(0),F(2))),((F(7),F(8)),(F(7),F(9)))]:
    try: enclose(F(0),L,R)
    except ValueError: pass
    else: raise AssertionError('impossible interval accepted')
print(f'{count} exact convex interval cases, asymmetric steps and uncertainties; 2 impossible enclosures rejected')
