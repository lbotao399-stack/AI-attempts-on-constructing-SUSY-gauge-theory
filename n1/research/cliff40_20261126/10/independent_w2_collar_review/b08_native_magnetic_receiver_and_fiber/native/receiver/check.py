from fractions import Fraction as Q
from json import dumps
def scale(a,b):return tuple(sorted(x*b for x in a))
def product(a,b):
    q=[x*y for x in a for y in b]
    return min(q),max(q)
def check(s, t1, t2, u1, u2, c1=None, d2=None):
    # Every interval is already scaled by actual common c2*h; c1 by c2.
    args=[t1,t2,u1,u2]+([] if c1 is None else [c1])+([] if d2 is None else [d2])
    assert s in [-1,1] and all(x[0]<=x[1] for x in args)
    a,b,w=scale(t1,-1),scale(u2,-s),scale(t2,s)
    if d2 is not None:
        v=(max(u1[0],d2[0]+a[0]),min(u1[1],d2[1]+a[1]))
        assert v[0]<=v[1], 'contradicts exact d2 identity'
    else:v=u1
    lower=product(a,b)[0]-product(v,w)[1]
    denom=None if c1 is None else a[0]+product(c1,scale(w,s))[0]
    return (lower>0,lower,denom)
def h(z):return abs(z*(2+z)/(2*(1+z)))
def run():
    m=Q(1,2592)
    assert [h(m),h(-m)]==[Q(5185,13442112),Q(5183,13431744)]
    # A set of endpoint arithmetic checks only; not physical data.
    for s in [-1,1]:
        out=check(s,(Q(-3,5),Q(-1,2)),scale((Q(1,2),Q(3,5)),s),
             (Q(-2,5),Q(-1,10)),scale((Q(1,3),Q(1,2)),-s),
             scale((Q(0),Q(1,3)),-s))
        assert out==(True,Q(13,60),Q(3,10))
        # Actual all-electric native identity mu=0 cannot pass the sign test.
        assert not check(s,(-1,-1),(-1,1),(0,0),(0,0))[0]
        for M in [0,1,2,100]:
            R=Q(12+12*M,18+24*M)
            assert Q(1,2)<=R<=Q(2,3)
            assert abs(-s+s*R)/2>=Q(1,6)>Q(1,32)
        # Cross term can have wrong sign but still fit inside the allowed margin.
        assert check(s,(-1,-1),scale((1,1),s),(Q(1,5),Q(1,5)),scale((1,1),-s))[1]==Q(4,5)
    assert Q(1,195689447424)<Q(1,311040)
    print(dumps(dict(scope='exact receiver arithmetic only; no full-law endpoint data',
       endpoint_h=[str(h(m)),str(h(-m))],both_signs=True,native_all_electric_abstains=True,
       normalized_pointwise_obstruction='1/6',shape_tolerance='1/32',extra_p_series=False),sort_keys=True))
if __name__=='__main__':run()
