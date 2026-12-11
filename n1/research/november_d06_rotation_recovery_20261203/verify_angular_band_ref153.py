"""Independent finite Fourier sign & scale audit; auxiliary rational identities only."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
from hashlib import sha1
import sys

D=Path(sys.argv[1])
pins={
    'marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d',
    'axial_marked_torque151.md':'a06fb27785fb63666c5590652f2e9242ba9b5357',
    'single_shear152.md':'660d61a5ebbb486f89918d2a2c01637cad5f91cf',
    'actual_variance_endpoint.md':'fe2de8ad9142b770af4af3c92f6054351554e8e0'
}
for f,sha in pins.items():
    b=(D/f).read_bytes(); assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha

F=97; n=12
def M(x):
    x=Q(x)
    return x.numerator*pow(x.denominator,-1,F)%F
I=22; assert I*I%F==F-1
omega=next(z for z in range(2,F) if pow(z,n,F)==1 and pow(z,n//2,F)!=1 and pow(z,n//3,F)!=1)
st={1:Q(3,4),2:Q(-3,20),3:Q(1,60)}
st.update({-s:-c for s,c in tuple(st.items())})
def orb(rep):return set(tuple(s*x%n for s,x in zip(ss,p)) for p in permutations(rep) for ss in product((-1,1),repeat=4))
@lru_cache(None)
def W(k,h): return pow(omega,sum(x*y for x,y in zip(k,h))%n,F)
def shift(h,t,s): return tuple(x+(s if l==t else 0) for l,x in enumerate(h))
def sym(h):return tuple(x%n for x in h)
profiles=[{(1,2,-2,1):Q(4,5),(-2,1,0,2):Q(-7,3),(1,0,3,-2):Q(1,9),(2,2,-1,0):Q(5,7)},
          {(2,3,0,1):Q(1,8),(-3,0,2,1):Q(4,9),(-1,3,1,2):Q(-1,2)}]
checks=nonzeros=0
for rep in ((0,1,2,0),(0,0,1,3),(1,1,2,0)):
    K=orb(rep)
    @lru_cache(None)
    def C(h):return M(Q(1,n**4))*sum(W(k,h) for k in K)%F
    def dc(h,i):return sum(M(c)*C(sym(shift(h,i,s))) for s,c in st.items())%F
    @lru_cache(None)
    def d(t):return pow(I,-1,F)*sum(M(c)*pow(omega,(t*s)%n,F) for s,c in st.items())%F
    for a in (Q(2,3),Q(3,7)):
        P=a*n
        for v in profiles:
            @lru_cache(None)
            def deriv(k,i):return sum(M(a**5*h[i]*x)*I*W(k,h) for h,x in v.items())%F
            for i,j in permutations(range(4),2):
                left=M(a**-2)*sum(M(x)*(h[i]*dc(h,j)-h[j]*dc(h,i)) for h,x in v.items())%F
                right=M(a**-2/P**4/a)*sum(d(k[j])*deriv(k,i)-d(k[i])*deriv(k,j) for k in K)%F
                assert left==right, (rep,a,i,j,left,right)
                checks+=1;nonzeros+=left!=0
assert nonzeros
nb=0
for s,t in product(range(-10,11),repeat=2):
    k=(s,t,s+t,0)
    assert 2*sum(x**4 for x in k)==sum(x*x for x in k)**2
    nb+=1
for H in range(1,13):
    # Injective projection gives (2H+1)^2 as an upper bound on the null sheet.
    sheet=[(s,t,s+t,0) for s,t in product(range(-H,H+1),repeat=2) if s*s+t*t+(s+t)**2<=H*H]
    assert len({(k[0],k[1]) for k in sheet})==len(sheet)<=(2*H+1)**2
print(f'PASS {len(pins)} source pins, {checks} independent physical D6/Fourier equalities ({nonzeros} nonzero mod 97), {nb} null-sheet quartics and 12 plane-count bounds.')
