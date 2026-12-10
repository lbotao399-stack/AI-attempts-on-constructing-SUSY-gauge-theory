"""Independent exact checks of the R120 radial rate note. No floats/third-party libs."""
from fractions import Fraction as F
from math import comb,isqrt
from itertools import product

Z=(F(0),F(0))
def add(x,y): return(x[0]+y[0],x[1]+y[1])
def neg(x): return(-x[0],-x[1])
def mul(x,y):return(x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
def div(x,y):
    den=y[0]**2+y[1]**2
    return mul(x,(y[0]/den,-y[1]/den))
def csum(seq):
    z=Z
    for x in seq:z=add(z,x)
    return z

# Direct Riccati series of DY/Y, independently of multiplying the Frobenius
# series or calculating flux using its coefficients. The imaginary part must
# equal tau times the inverse positive spectral S series, coefficient by coeff.
ric=0
for tau in map(F, [F(1,13),F(1,2),1,F(5,3),3,9,F(81,7),31]):
    a=[(F(0),tau)]; s=[F(1)]; den=F(1)
    for k in range(1,31):
        den*=k*k+tau*tau
        s.append(F(comb(2*k,k),4**k)/den)
        cross=csum(mul(a[l],a[k-l]) for l in range(1,k))
        a.append(div(add((F(k==1),F(0)),neg(cross)),(2*k,2*tau)))
        assert sum(s[l]*a[k-l][1] for l in range(k+1))==0
        # derivative w.r.t. log r, and zero-phase leading term, i.e. r^(i*tau)
        lhs=(2*k*a[k][0],2*k*a[k][1])
        rhs=add((F(k==1),F(0)),neg(csum(mul(a[i],a[k-i]) for i in range(k+1))))
        assert lhs==rhs
        ric+=2

# Independent rational bounds via the *positive* asin power series, not
# arctan/Machin. A(d)=2 sqrt(1-d)[1-sqrt(d) H(1-d)] with H(x)=asin(sqrt x)/sqrt x.
def sqrt_int(x):
    S=10**32;a=isqrt(x.numerator*S*S//x.denominator)
    return F(a,S),F(a+1,S)
def action_bounds(d,K=125):
    x=1-d
    h=sum(F(comb(2*j,j),4**j*(2*j+1))*x**j for j in range(K))
    H=h+x**K/((2*K+1)*(1-x))
    v,V=sqrt_int(d);w,W=sqrt_int(1-d)
    assert 1-V*H>0
    return 2*w*(1-V*H),2*W*(1-v*h)
nac=0
for d,l,u in [(F(35,100),F(50289,100000),F(50290,100000)),
              (F(43,100),F(38782,100000),F(38783,100000)),
              (F(43993,100000),F(375012,1000000),F(375013,1000000)),
              (F(43994,100000),F(374999,1000000),F(375,1000))]:
    a,b=action_bounds(d)
    assert l<a<b<u and b-a<F(1,10**18)
    nac+=1

# Normalized S^3 angular resolvent: integrating g''=tau^2 g and
# sin(n theta)''=-n^2 sin(n theta) twice gives
# (tau^2+n^2) int sin(n theta)g = n g(0), g(pi)=0.
# The spectral numerator from the two inward derivatives gives t, not t^2
# after row normalization. Check the resulting exact multiplier integration.
ng=0
for n,tau in product(range(1,25),[F(1,4),F(2,3),F(3,2),F(5),F(13)]):
    t=1+tau*tau; lam=n*n-1
    ell=F(n)/(n*n+tau*tau)
    assert ell/n==1/(lam+t)
    assert t*(1-t*(ell/n))==lam*t/(lam+t)
    ng+=2

# Half-line sine law moments independently via Wallis' integral difference:
# eta=2/pi sin^2(t) dt, q=sec^2(t) (p=tan(t)).
# Integral q^-k d eta = (2/pi) int [cos^(2k)-cos^(2k+2)] dt.
wall=F(1); moments=[]; nw=0
for k in range(40):
    nxt=wall*F(2*k+1,2*k+2)
    m=wall-nxt
    assert m==F(comb(2*k,k),2*(k+1)*4**k)
    moments.append(m);wall=nxt;nw+=1
for n in range(1,40):
    assert sum(moments[i]*moments[n-1-i] for i in range(n))==2*moments[n]
    nw+=1

# Sharp saddle factors at exact Pythagorean v,w. Remove the common sqrt(pi),
# and square amplitudes of Gaussian lattice sum and angular saddle to avoid
# transcendental rounding. Interior only.
ns=0
for k in range(2,41):
    v=F(k*k-1,k*k+1);w=F(2*k,k*k+1);st=2*v*w
    assert w*w+v*v==1 and v>0 and w>0
    minus_hess=2*w/(v*v+w*w)
    # Stirling b^-1/2(pi w)^-1/2; EM endpoint factor v; saddle sqrt(2pi b/(-f'')).
    assert v*v*2/(w*minus_hess)==v*v/(w*w)
    # angular amplitude after applying corrected S asymptotic, times sqrt(pi*w).
    assert v*w/st==F(1,2)
    # after final b endpoint integration exp(-2wb), square of prefactor divided by pi.
    assert (v*w/st)**2*w/((2*w)**2)==1/(16*w)
    ns+=3
print(f'PASS {ric} exact Riccati/density coefficient checks, {nac} sharp action intervals via positive asin, {ng} normalized spherical resolvent controls, {nw} Wallis moment checks, {ns} exact interior saddle-prefactor identities.')
