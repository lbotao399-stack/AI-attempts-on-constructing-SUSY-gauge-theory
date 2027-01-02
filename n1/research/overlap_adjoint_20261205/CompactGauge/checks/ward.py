"""Exact checks of the clover, the physical calibration and the projection error."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from channels import gamma, c, chir, planes, axes
from matrix import add, ident, mul, scale, tr, kron, pf
from finite import exterior


def clover():
    blades=[mul(gamma[i],gamma[j]) for i,j in planes]
    for f in product((-1,0,1),repeat=6):
        g=add(*(scale(b,x) for b,x in zip(blades,f)))
        pair=f[0]*f[5]-f[1]*f[4]+f[2]*f[3]
        assert mul(g,g)==add(scale(ident(4),-sum(x*x for x in f)),scale(chir,2*pair))
        assert mul(tr(g),c)==scale(mul(c,g),-1)
    assert mul(c,add(*gamma))[0][2]==1j-1
    assert 96*Q(1,240)**2==Q(1,600)
    for g in gamma:
        assert mul(c,g)==tr(mul(c,g))


def calibration():
    # The strict spectral floor is checked without rounding radicals.
    assert 24*Q(1,60)==Q(2,5)
    assert (28*Q(1,12)+Q(2,5))**2<8
    for num,den,m in product(range(11),range(1,13),[Q(0),Q(1,31),Q(1,2),Q(1)]):
        x,y=Q(num),Q(den)
        p=x*x/(x*x+y*y)
        w=x*y/(x*x+y*y)
        assert p*p+w*w==p
        a,b=m+(1-m)*p,(1-m)*w
        t=p+m*m*(1-p)
        assert a*a+b*b==t
        if not t:
            continue
        real=((1-p)*a-w*b)/t
        imag=(-w*a-(1-p)*b)/t
        reading=-w*imag
        assert 2*p*real-w*imag==(1+2*m)*reading
        assert reading==p*(1-p)/t and p*(1-p)<=reading<=1
        assert p*real==m*reading
    # Evaluate the original polynomial, including a single chiral zero pair.
    i=ident(4)
    for d in [scale(add(i,chir),Q(1,2)),scale(add(i,scale(chir,-1)),Q(1,2)),
              kron([[Q(4,5),Q(2,5)],[Q(-2,5),Q(4,5)]],ident(2))]:
        p=mul(tr(d),d)
        assert p==scale(add(d,tr(d)),Q(1,2))
        for m in [0,Q(1,7),1]:
            mm=mul(c,add(scale(i,m),scale(d,1-m)))
            def response(r):
                f=mul(r,add(i,scale(d,-1)))
                # Coefficient of two left tags is minus their ordered moment.
                return sum(exterior(mm,[u,v]).get(3,0) for u,v in zip(f,tr(c)))
            assert response(p)==m*response(add(d,scale(p,-1)))
            if m==0 and not pf(mm):
                assert response(add(d,scale(p,-1)))==0
                assert any(exterior(mm,[u,v]).get(3,0) for u,v in product(i,i))


def patch():
    for n in [4,7,11]:
        # Nonsymmetric tridiagonal with positive real part.
        a=[[3*(i==j)+(i-j)*(abs(i-j)==1) for j in range(n)] for i in range(n)]
        from roots import invert
        _,g=invert(a)
        for k in range(1,n):
            _,h=invert([row[:k] for row in a[:k]])
            corr=mul([row[k:] for row in g[:k]], [row[:k] for row in a[k:]],h)
            assert [list(row[:k]) for row in g[:k]]==add(h,scale(corr,-1))


if __name__=='__main__':
    clover()
    calibration()
    patch()
    print('729 clovers; mass response, zero-mode controls and patch identities passed')
