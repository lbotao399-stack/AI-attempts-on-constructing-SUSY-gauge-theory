"""Exact arithmetic fixture for a fixed-terminal *signed* nested ratio."""
from itertools import product
from fractions import Fraction as F
from fixed_link_jet import pin_sources
from two_tag_incident import A,I,mul,inv

FINE=9
COARSE=3
E=4*COARSE**4
POINTS=43**4

def travel(x,steps,seam):
    y=list(x)
    q=I
    for d,s in steps:
        t=(y[d]+s)%FINE
        if seam and d==1 and (y[d] if s>0 else t)==FINE-1:
            q=mul(q,A if s>0 else inv(A))
        y[d]=t
    return q

def prediction(x,d,u,seam):
    y=list(x);y[d]=(y[d]+3)%FINE
    steps=[(i,1 if a>0 else -1) for i,a in enumerate(u) for _ in range(abs(a))]
    return mul(mul(travel(x,steps,seam),
                   travel(tuple((i+j)%FINE for i,j in zip(x,u)),[(d,1)]*3,seam)),
               inv(travel(tuple(y),steps,seam)))

def check():
    pin_sources()
    altered=0
    for x in product(range(0,FINE,3),repeat=4):
        for d in range(4):
            q=prediction(x,d,(0,0,0,0),True)
            is_cut=d==1 and x[1]==6
            altered+=is_cut
            assert q==(A if is_cut else I)
            for u in [(0,1,-2,0),(-21,21,21,-21),(3,-18,0,4)]:
                assert prediction(x,d,u,True)==q
    assert E==324 and altered==27
    # beta_rep=2 log 2, penalty=5/2, z=5 log 2; common positive
    # Haar factor cancels. The relative trace is 1 vs 3/5.
    K=[F(1),F(2)**(-2*altered)]
    fine=[F(1),-3*F(2)**52]
    h=F(1,POINTS)
    A_cond=[1-h,F(0)] # complement of offset zero, and offset zero
    # Actually sum the two distinguishable tag groups, not only their mean.
    raw_N=sum(f*k*m*o for (f,k,obs) in zip(fine,K,[(0,1),(1-h,-h)])
                      for m,o in zip((h,1-h),obs))
    W=[f*k for f,k in zip(fine,K)]
    Z=sum(W);total_abs=sum(map(abs,W))
    exact=raw_N/Z
    assert exact==sum(w*a for w,a in zip(W,A_cond))/Z==4*(1-h)
    delta=h/2
    approximate=sum(w*a for w,a in zip(W,(1-h+delta,-delta)))/Z
    assert approximate-exact==delta*total_abs/abs(Z)==7*delta
    wrong=sum(f*a for f,a in zip(fine,A_cond))/sum(fine)
    assert wrong<0<exact
    return {'edge_count':E,'altered':altered,'relative_K':[str(k) for k in K],
            'status':'EXACT_SIGNED_FIXTURE_NOT_A_PHYSICAL_CALENDAR',
            'Z':str(Z),'absolute_mass':str(total_abs),'p_minus':str(-W[1]/total_abs),
            'exact':str(exact),'approximate_K_retained':str(approximate),
            'absolute_error':str(approximate-exact),'incorrect_drop_K':str(wrong)}
if __name__=='__main__':
    import json
    print(json.dumps(check(),indent=2))
