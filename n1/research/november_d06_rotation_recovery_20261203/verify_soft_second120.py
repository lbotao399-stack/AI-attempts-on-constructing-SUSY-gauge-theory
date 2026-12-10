from fractions import Fraction as Q
from itertools import product
# Test exact three-node difference with positive spectral weights,
# contact independence, UV suppression relative to strict DC and monotonic comparison.
cnt=0
for q,x,dx,dy in product([Q(1,2),Q(3,4),Q(7,8),Q(1,10)],range(1,5),range(1,7),range(1,7)):
    s=(1-q)**2/q;c=(1-q**12)*(1-q*q)/q
    y=x+dx;z=y+dy
    H=lambda u:c/(s+u)-Q(17,13)
    R=Q(dx,dy)
    L=H(x)-H(y)-R*(H(y)-H(z))
    assert L==c*dx*(z-x)/((s+x)*(s+y)*(s+z))>0
    assert L<=H(x)-H(y)
    assert L/(c/s)<=Q(dx*(z-x),1)/(s*s)
    assert 1-(1+R)+R==0
    assert (1-Q(x,2))-(1+R)*(1-Q(y,2))+R*(1-Q(z,2))==0
    cnt+=1
# Exact cyclic thermal sums on compatible even grids in Q[ζ]/Φ_N(ζ).
import sympy as S
tr=0; X=S.symbols("X")
for N in (16,24,32,36):
    mod=S.Poly(S.cyclotomic_poly(N,X),X,domain=S.QQ)
    def red(p):return S.Poly(p,X,domain=S.QQ).rem(mod)
    def c(k):return red((X**(k%N)+X**((-k)%N))/2)
    for n in range(1,N//16+1):
        cs=[c(n*2**j) for j in range(3)]
        xs=[red(2)-2*t for t in cs]
        r=(xs[1]-xs[0])*S.invert(xs[2]-xs[1],mod)
        r=red(r)
        for q in (S.Rational(1,2),S.Rational(4,5)):
            vals=[]
            for j,x in enumerate(xs):
                direct=sum((c(n*(2**j)*t)*(q**t+q**(N-t)) for t in range(N)),red(0))
                want=red(red((1-q**N)*(1-q*q))*S.invert(red((1-q)**2)+q*x,mod))
                assert red(direct-want).is_zero
                vals.append(want)
            L=red(vals[0]-vals[1]-r*(vals[1]-vals[2]))
            den=red(S.prod(red((1-q)**2/q)+x for x in xs))
            rhs=red(red((1-q**N)*(1-q*q)/q)*(xs[1]-xs[0])*(xs[2]-xs[0])*S.invert(den,mod))
            assert L==rhs
            assert red(cs[0]-(red(1)+r)*cs[1]+r*cs[2]).is_zero
            tr+=1
print(f"PASS {cnt} exact rational positive second differences/contact/UV/first-drop checks; {tr} exact cyclotomic cyclic spectral and first-clock identities.")
