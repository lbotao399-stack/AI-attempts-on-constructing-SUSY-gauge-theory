"""R120 native Wilson radial-rate exact controls; math standard library, no floats."""
from fractions import Fraction as Q
from math import comb, isqrt, factorial
from itertools import product

def zadd(z,w): return (z[0]+w[0],z[1]+w[1])
def zmul(z,w): return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def conj(z): return z[0],-z[1]
def recip(z):
    n=z[0]**2+z[1]**2
    return z[0]/n,-z[1]/n
def zzsum(ss):
    a=(Q(0),Q(0))
    for z in ss: a=zadd(a,z)
    return a
def scalar(x,z): return x*z[0],x*z[1]
def check_series():
    n=24;c=0
    for tau in [Q(0),Q(1,7),Q(1,2),Q(1),Q(7,3),Q(5),Q(19),Q(71,2)]:
        y=[(Q(1),Q(0))]
        for k in range(1,n+1):
            y.append(zmul(y[-1],recip((4*k*k,4*k*tau))))
        den=Q(1)
        for k in range(n+1):
            if k: den*=k*k+tau*tau
            v=zzsum(zmul(y[p],conj(y[k-p])) for p in range(k+1))
            assert v==(Q(comb(2*k,k),4**k)/den,Q(0))
            # Conserved radial flux Im(conj(Y) D_x Y) with leading r^(i tau)
            d=zzsum(zmul(zmul((2*p,tau),y[p]),conj(y[k-p])) for p in range(k+1))
            assert d[1]==(tau if k==0 else 0)
            c+=2
    return c

def atan_bounds(z,n=28):
    assert 0<=z<1 and n%2==0
    a=sum(((-1)**i*z**(2*i+1)/(2*i+1) for i in range(n)),Q(0))
    return a,a+z**(2*n+1)/(2*n+1)
def sqrt_bounds(x):
    S=10**22
    w=isqrt(x.numerator*S*S//x.denominator)
    return Q(w,S),Q(w+1,S)
def action(d):
    x,X=sqrt_bounds(1-d);y,Y=sqrt_bounds(d)
    # atan(x/y)=pi/4+atan((x-y)/(x+y)), Machin pi/4=4atan(1/5)-atan(1/239).
    l1,h1=atan_bounds(Q(1,5));l2,h2=atan_bounds(Q(1,239))
    lo=(x-Y)/(x+Y);hi=(X-y)/(X+y)
    assert 0<=lo<=hi<1
    la=4*l1-h2+atan_bounds(lo)[0];ha=4*h1-l2+atan_bounds(hi)[1]
    return 2*(x-Y*ha),2*(X-y*la)
def chk_action():
    checks=[(Q(35,100),Q(50289,100000),Q(5029,10000)),
           (Q(43,100),Q(38782,100000),Q(38783,100000)),
           (Q(4399,10000),Q(37505,100000),Q(37506,100000)),
           (Q(43993,100000),Q(375012,1000000),Q(375013,1000000)),
           (Q(43994,100000),Q(374999,1000000),Q(3,8))]
    for d,lo,hi in checks:
        l,h=action(d)
        assert lo<l<h<hi and h-l<Q(1,10**19)
    return len(checks)
def check_max():
    cnt=0
    for b,tau in product(range(2,28),[Q(0),Q(1,5),Q(3),Q(6),Q(19),Q(25,2)]):
        u=tau*tau
        kmax=isqrt(max(0,(b*b*u.denominator-u.numerator)//u.denominator))
        P=[Q(1)];s=Q(1)
        for k in range(1,3*b+1):
            P.append(P[-1]*b*b/(k*k+u))
            s+=Q(comb(2*k,k),4**k)*P[-1]
        assert max(P)==P[kmax] and P[kmax]/(2*kmax+1)<=s<=(2*b+3)*P[kmax]
        assert P[2*b+1]<=P[2*b]/4
        cnt+=1
    return cnt
def check_limit():
    # sine spectral moments via exact beta integral ratio in k twice the half angle:
    # m_n= 1/pi B(3/2,n+1/2) so m_n/m_(n-1)=(n-1/2)/(n+1).
    m=Q(1,2);coeff=[]
    for n in range(24):
        if n:m*=Q(2*n-1,2*n+2)
        assert m==Q(comb(2*n,n), (n+1)*2*4**n)
        coeff.append(m)
        # (1-u)^1/2 = 1-u*sum m_n u^n, check using square
        if n:
            assert sum(coeff[i]*coeff[n-1-i] for i in range(n))==2*coeff[n]
    cs=[factorial(n)*coeff[n-1]/(2*n-1) for n in range(1,5)]
    assert cs==[Q(1,2),Q(1,12),Q(3,40),Q(15,112)]
    return len(coeff)
if __name__=="__main__":
    print("R120 exact:",check_series(),"imaginary-order Frobenius product/flux coefficients;",
          chk_action(),"certified strict action intervals;",
          check_max(),"max-term bounds;",check_limit(),"sine-law cumulant coefficients; PASS")
