from fractions import Fraction as Q
from itertools import product
from math import factorial

def admission(a,N,p,C,allowance):
    if not (0<=a<1 and N>=1 and p>=0 and C>=0 and allowance>=0):
        return None, False
    bound=C*a**N*(N+2)**p*factorial(p)/(1-a)**(p+1)
    return bound,bound<=allowance

def read_ids(boxes, cycle, L, s):
    # (origin_cell, interval lengths); count canonical positive links,
    # whose identity is (positive-origin fine site, positive axis).
    # Whole collar is a certified superset, not atom-minimal read support.
    out=set()
    assert L>=3 and L%2 and s>=1
    for origin,width in boxes:
        assert len(origin)==len(width)==4 and all(s<=w<=2*s for w in width)
        sides=[range(L*(o-s),L*(o+w+s)) for o,w in zip(origin,width)]
        vertices={tuple(t%P for t,P in zip(q,cycle)) for q in product(*sides)}
        for x in vertices:
            for j,P in enumerate(cycle):
                y=x[:j]+((x[j]+1)%P,)+x[j+1:]
                if y in vertices:
                    out.add((x,j))
    assert len(out)<=4*len(boxes)*(4*L*s)**4
    return out

a=Q(1,4); N=3; p=2; C=Q(1)
b,yes=admission(a,N,p,C,Q(2)); assert yes
# Exact infinite polynomial tail, via the three geometric moments.
true=a**N*((N+2)**2/(1-a)+2*(N+2)*a/(1-a)**2+a*(1+a)/(1-a)**3)
assert true<=b and not admission(a,N,p,C,Q(1))[1]
assert admission(Q(1),N,p,C,Q(100))==(None,False)
assert admission(Q(0),N,p,C,Q(0))==(Q(0), True)
cycle=(24,)*4; B=((0,0,0,0),(1,1,1,1)); Cbox=((1,0,0,0),(1,1,1,1))
links=read_ids([B,Cbox],cycle,3,1); assert len(links)==31347
assert read_ids([B,B],cycle,3,1)==read_ids([B],cycle,3,1)
wrapped=(((8,0,0,0),(1,1,1,1)))
assert read_ids([B],cycle,3,1)==read_ids([wrapped],cycle,3,1)
print("tail",true,"bound",b,"neighbors unique",len(links))
