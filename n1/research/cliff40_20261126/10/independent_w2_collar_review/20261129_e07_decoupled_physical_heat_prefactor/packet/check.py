from fractions import Fraction as F
from eigen import q

def power_sum(power, N=10):
    batches=[q(n) for n in range(1,N+1)]
    lo=1+sum(l**power for l,u in batches)
    r=F(8,2*N+3)
    assert 0<r<1
    hi=1+sum(u**power for l,u in batches)+batches[-1][1]**power*r**power/(1-r**power)
    return lo,hi

def test():
    n=6
    plaquettes=[((x,y,z,0),((x+1)%n,y,z,1),(x,(y+1)%n,z,0),(x,y,z,1))
                 for x in range(n) for y in range(n) for z in range(n) if (x+y)%2==0]
    assert len(plaquettes)==108 and len({e for p in plaquettes for e in p})==432
    l5,u5=power_sum(20); l6,u6=power_sum(24)
    lo,hi=l5/u6,u5/l6
    assert F("1.01013186531")<lo<hi<F("1.01013186533")
    assert F("2.97051477182")<lo**108<hi**108<F("2.97051477184")
    print('one plaquette:',float(lo),float(hi))
    print('108 plaquettes:',float(lo**108),float(hi**108))
    # Exact support argument for two-level plaquette product, each rho>1.
    for k in (F(1,4),F(9,10)):
        base=(1+k**5)/(1+k**6)
        assert base>1 and base**108>base
    print('PASS directed kinetic product and geometric irrep tail')
if __name__=='__main__':test()
