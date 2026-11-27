"""Exact raw mixed jet of two selected native bond labels at each incident bond."""
import itertools, json
from fractions import Fraction as F
from two_tag_incident import zero,A,I,V,connector,pw,form,pin_sources,apow
from fixed_link_jet import jet

def raw_mixed(n,z):
    a,b,c,d=n
    q,x,y,h=z
    if not q: raise ValueError('zero total raw weight')
    return d/q-(b*y+c*x+a*h)/q**2+2*a*x*y/q**3

def solve(axis='incoming_Rep.beta'):
    pin_sources()
    if axis!='incoming_Rep.beta': raise ValueError('reject Wilson bare beta')
    label0=(zero,(0,0,1,0))
    label1=(zero,(0,1,0,0))
    assert [connector(zero,1,x) for x in label0]==[A,I]
    assert [connector(zero,2,x) for x in label1]==[I,A]
    assert all(1-apow(i)[0]>0 for i in range(1,7))
    # The same pairwise predictor cutoff proof applies to both incident bonds.
    bond=lambda d,j: (pw((label0,label1)[d][j]),jet(0,2,form(V),form(connector(zero,d+1,(label0,label1)[d][j])))[:2])
    z=[F(0)]*4
    n=[F(0)]*4
    rows=[]
    for i,j in itertools.product(range(2),repeat=2):
        p,(k,kb)=bond(0,i)
        q,(l,lb)=bond(1,j)
        w=p*q
        raw=[w*k*l,w*kb*l,w*k*lb,w*kb*lb]
        z=[a+b for a,b in zip(z,raw)]
        if bool(i)^bool(j): n=[a+b for a,b in zip(n,raw)]
        rows.append([i,j,*map(str,raw)])
    def slope(d):
        p,(k,kb)=bond(d,0)
        q,(l,lb)=bond(d,1)
        return p*q*(kb*l-k*lb)/(p*k+q*l)**2
    mixed=raw_mixed(n,z)
    a,b=slope(0),slope(1)
    return {'status':'TWO_BONDS_FOUR_NATIVE_LABELS_RESTRICTED',
            'rows':rows,'Z':list(map(str,z)),'N_xor':list(map(str,n)),
            'slopes':list(map(str,(a,b))),'exact_mixed':str(mixed),
            'independent_check':str(-2*a*b),'naive_unweighted_slope_product':str(a*b)}

if __name__=='__main__': print(json.dumps(solve(),indent=2))
