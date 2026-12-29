from fractions import Fraction as F
from random import Random
from itertools import product
import mpmath as M
M.mp.dps=70
rng=Random(305221)
def mp(x):return M.mpf(x.numerator)/x.denominator
def log(x):return M.log(mp(x))
def close(a,b):return abs(a-b)<M.mpf('1e-57')
checks=0; numerical=0
for trial in range(90):
    a=F(1,rng.randrange(2,20)); w=F(1,101); wp=F(2,9); dw=wp-w
    m2=a*a*w; mp2=a*a*wp
    mu=m2/(1-m2); mup=mp2/(1-mp2)
    rows=[]
    for _ in range(7):
        c2=[F(rng.randrange(0,11),10) for _ in range(4)]
        pen=[F(rng.randrange(0,6),10) for _ in c2]
        P0=F(rng.randrange(1,9)); P1=P0
        rs=[a*a*dw*(1-c)/(c+m2*(1-c)) for c in c2]
        for c in c2:
            P0*=c+m2*(1-c); P1*=c+mp2*(1-c)
        L=P1/P0
        assert L==__import__('math').prod(1+r for r in rs)
        X=lambda v:sum(1/(c+v)-1/(c+p+v) for c,p in zip(c2,pen))
        Lpen=__import__('math').prod(((1-mp2)/(1-m2))*(c+p+mup)/(c+p+mu) for c,p in zip(c2,pen))
        # Four identical slots per native pair packet, so exponent 1.
        assert X(mu)>=X((mu+mup)/2)>=X(mup)>=0
        assert L>=Lpen
        loss=log(L/Lpen)
        assert loss>=-M.mpf('1e-60') and loss<=mp((mup-mu)*X(mu))+M.mpf('1e-60')
        for r in rs:
            cur=mp(r)-M.log1p(mp(r)); assert 0<=cur<=mp(r*r/2)+M.mpf('1e-60')
        rows.append((P0,P1,L,rs));checks+=4;numerical+=2+len(rs)
    Z0=sum(x[0] for x in rows); Z1=sum(x[1] for x in rows)
    pi=[x[0]/Z0 for x in rows]; pip=[x[1]/Z1 for x in rows]
    assert sum(pi)==sum(pip)==1
    entropy=sum(mp(p)*log(p/q) for p,q in zip(pi,pip))
    ElogL=sum(mp(p)*log(x[2]) for p,x in zip(pi,rows))
    curvature=sum(mp(p)*sum(mp(r)-M.log1p(mp(r)) for r in x[3]) for p,x in zip(pi,rows))
    center=sum(p*sum(x[3]) for p,x in zip(pi,rows))
    assert close(entropy,log(Z1/Z0)-ElogL)
    assert close(entropy,curvature+log(Z1/Z0)-mp(center))
    assert entropy>=-M.mpf('1e-60')
    # Chain split into coarse class parity and true fine conditional.
    coarse0=[sum(pi[j] for j in range(7) if j%2==k) for k in range(2)]
    coarse1=[sum(pip[j] for j in range(7) if j%2==k) for k in range(2)]
    ce=sum(mp(p)*log(p/q) for p,q in zip(coarse0,coarse1))
    fe=sum(mp(pi[i])*log((pi[i]/coarse0[i%2])/(pip[i]/coarse1[i%2])) for i in range(7))
    assert close(entropy,ce+fe); checks+=2;numerical+=4
print(f'PASS: {checks} exact rational normalization/likelihood/monotone-trace identities and {numerical} 70-digit logarithmic entropy/loss/curvature checks')
