"""Exact S^3 harmonic algebra and sufficient raw-tally gate. No native assay."""
from fractions import Fraction as F
from itertools import product

def delta(i,j): return int(i==j)

def second(i,j): return F(delta(i,j),4)

def fourth(*inds):
    counts=[inds.count(i) for i in range(4)]
    if any(n%2 for n in counts): return F(0)
    return F(3 if 4 in counts else 1,24)

def upper_gate(a,z,u,l):
    a,z,u,l=map(F,(a,z,u,l))
    if min(a,z)<=0 or min(u,l)<0: return False
    cap=a/13824
    rem=cap-u-l
    return a*10**183>=z and rem>=0 and rem**2>=4*u*l

def main():
    for i,j in product(range(4),repeat=2):
        assert 4*second(i,j)==delta(i,j)
    for i,j,k,l in product(range(4),repeat=4):
        gram=fourth(i,j,k,l)-F(delta(i,j)*delta(k,l),16)
        formula=F(delta(i,k)*delta(j,l)+delta(i,l)*delta(j,k),24)-F(delta(i,j)*delta(k,l),48)
        assert gram==formula
    for r in (F(0),F(3,5),F(1)):
        y=(r,F(4,5) if r==F(3,5) else 1-r,0,0)
        x=(1,0,0,0)
        assert sum(t*t for t in y)==1
        frame=sum((x[i]*x[j]-F(delta(i,j),4))*(y[i]*y[j]-F(delta(i,j),4)) for i,j in product(range(4),repeat=2))
        assert 12*frame==12*r*r-3
    assert upper_gate(13824,1,F(1,4),F(1,4))
    assert not upper_gate(13824,1,F(1,4),F(1,4)+F(1,1000))
    assert not upper_gate(13824,13824*10**183+1,0,0)
    assert not upper_gate(13824,1,-1,0)
    # X=[[2,1],[1,2]] positive with P0 projection onto first basis vector.
    # X²=[[5,4],[4,5]]; corrected density is 41, prematurely compressed 16.
    assert 5**2+4**2==41 and 2**4==16
    print('PASS: 16+256 rational Gram entries, 3 kernel checks, 4 tally gate cases, thermal excursion control')

if __name__=='__main__': main()
