from fractions import Fraction as F
from math import factorial

def I(mu,beta,terms=45):
    b=F(beta,2)
    t=b**mu/factorial(mu)
    h=t
    for k in range(1,terms+1):
        t *= b*b/(k*(k+mu)); h+=t
    next_ratio=b*b/((terms+1)*(terms+mu+1))
    assert next_ratio<1
    return h,h+t*next_ratio/(1-next_ratio)

def q(n,beta=8):
    a,b=I(n+1,beta); l,u=I(1,beta)
    return a/u,b/l

def test():
    before=F(1)
    for n in range(1,55):
        lo,hi=q(n); assert 0<lo<hi<before
        before=lo
        # Jensen bound implies each ratio is no larger than 1/(1+a).
        v_lo,v_hi=I(n,8); a,b=I(n+1,8)
        assert b/v_lo < 1/(1+F(2*n+1,16))
    eps=F(1,10**6)
    for ratio in (1,10**3,10**12):
        cutoff=next(L for L in range(54) if q(L+1)[1]*ratio<=eps/(1-eps))
        print('ratio U/Z_L',ratio,'L',cutoff,'q upper',format(float(q(cutoff+1)[1]),'.8g'))
    # Positive two-block exact transfer: K=diag(1, 1/100), V=diag(1,100).
    # X=I and Z is evenly split despite very small omitted heat eigenvalue.
    k=F(1,100); v=1/k; x=k*v; h=v*v*k*x**4
    assert h*k==1 and h*k/(1+h*k)==F(1,2)
    print('PASS directed Bessel bounds and positive transfer no-spectrum-only control')
if __name__=='__main__':test()
