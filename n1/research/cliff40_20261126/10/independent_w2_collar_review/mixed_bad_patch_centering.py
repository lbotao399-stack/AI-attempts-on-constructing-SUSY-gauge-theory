"""Exact coefficient check: normalized W5 mixed derivative with local bad event."""
from fractions import Fraction as F

def moment(p, x):
    return sum(w*v for w,v in zip(p,x))
def mul(*xs):
    from math import prod
    return tuple(prod(v) for v in zip(*xs))
def add(*xs):
    return tuple(map(sum,zip(*xs)))
def center(p,x):
    a=moment(p,x)
    return tuple(v-a for v in x)
def cov(p,x,y):
    return moment(p,mul(x,center(p,y)))

def direct(p,f,fs,ft,fst,s,t,k):
    st=add(mul(s,t),k)
    z0=moment(p,f)
    zs=moment(p,add(fs,mul(f,s)))
    zt=moment(p,add(ft,mul(f,t)))
    zst=moment(p,add(fst,mul(fs,t),mul(ft,s),mul(f,st)))
    ds,dt,dst=(moment(p,x) for x in (s,t,st))
    return zst-zs*dt-zt*ds+z0*(2*ds*dt-dst)

def connected(p,f,fs,ft,fst,s,t,k):
    sc,tc=center(p,s),center(p,t)
    return (moment(p,fst)+cov(p,fs,t)+cov(p,ft,s)+cov(p,f,k)
            +moment(p,mul(f,sc,tc))-moment(p,f)*cov(p,s,t))

def check(p,f,fs,ft,fst,s,t,k,p_bad):
    dd=direct(p,f,fs,ft,fst,s,t,k)
    cc=connected(p,f,fs,ft,fst,s,t,k)
    assert dd==cc
    m=lambda x:max(map(abs,x))
    ub=p_bad*(m(fst)+2*m(fs)*m(t)+2*m(ft)*m(s)+(2*m(k)+5*m(s)*m(t))*m(f))
    assert abs(cc)<=ub
    return cc,ub

def main():
    p=(F(1,23),F(2,23),F(7,23),F(13,23))
    e=(1,0,1,0); p_bad=moment(p,e)
    f,fs,ft,fst=(mul(e,v) for v in ((2,1,-1,3),(0,2,1,-1),(1,-2,0,1),(-1,1,1,0)))
    s,t,k=(3,-1,0,-2),(2,-3,4,1),(5,0,1,3)
    cc,ub=check(p,f,fs,ft,fst,s,t,k,p_bad)
    z=(0,)*4
    bad=direct(p,f,fs,ft,fst,s,t,z)
    assert cc!=bad and cc-bad==cov(p,f,k)
    print('bad p=',p_bad,'mixed=',cc,'bound=',ub,'without contact=',bad,'contact=',cc-bad)
    print('PASS: exact quotient coefficient, centered formula, event-weight bound and missing-contact negative control')

if __name__=='__main__':main()
