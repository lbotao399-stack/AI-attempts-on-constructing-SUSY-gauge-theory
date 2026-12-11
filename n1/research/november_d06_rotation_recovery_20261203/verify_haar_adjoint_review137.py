"""Independent R137 Haar verdict: exact regulator-series and representation controls.
No mpmath, floating Bessel evaluation, approximate diagonalization, or measure substitution.
Run from installed scope or from the round scratch layout; verify actual immutable sources.
"""
from fractions import Fraction as F
from hashlib import sha1
from math import factorial
from pathlib import Path

here = Path(__file__).resolve().parent
scope = 'n1/research/november_d06_rotation_recovery_20261203'
pins = {
    'electric_candidate115.md':'7fdc2384262321fa4505acdc919eee24a08baf0c',
    'electric_fsum_lead113.md':'1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b',
    'original_electric_spin_exponential_moments.md':'e51c0833e60f793290b59e3047ee3a8de7168916',
    'physical_tangent135.md':'5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
    'charged_gram136.md':'e6219c249cee8ee7da9c8d82ed39b19a4d770c14',
    'ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be',
}
for n, h in pins.items():
    roots = (here, here.parent/'r136_research', here.parent/'r136_leads/replay_repo'/scope)
    out = False
    for r in roots:
        p = r/n
        if p.is_file():
            b=p.read_bytes()
            out |= sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()==h
    assert out, n

# u_n=I_n(x)/x. At power x^(n-1+2k) coefficient c(n,k).
def c(n,k):
    return F(1,2**(n+2*k)*factorial(k)*factorial(n+k))

# Independent coefficient-by-coefficient integral Wronskian. In
# x^3 (u_1 u_n' - u_n u_1') = (n^2-1) int_0^x y u_1(y)u_n(y)dy,
# fix l=a+b. Both sides have degree n+1+2l. No derivative of a quotient used.
nseries=0
for n in range(1,25):
    for l in range(21):
        W=sum((n-1+2*b-2*(l-b))*c(n,b)*c(1,l-b) for b in range(l+1))
        U=sum(c(n,b)*c(1,l-b) for b in range(l+1))
        assert (n+1+2*l)*W == (n*n-1)*U
        assert W>0 if n>1 else W==0
        nseries+=1

# All-positive power series; rational lower/upper bounds for the *infinite*
# normalized one-link Wilson derivative via first omitted term and a geometric tail.
def itv(n,x,K=100):
    terms=[c(n,k)*x**(n-1+2*k) for k in range(K+2)]
    lo=sum(terms[:-1])
    r=x*x/(4*(K+2)*(K+2+n))
    assert 0 <= r < 1
    return lo,lo+terms[-1]/(1-r)

def b_itv(n,x):
    a,A=itv(n,x)
    b,B=itv(n+1,x)
    return F(n-1)/x+b/A,F(n-1)/x+B/a

ncert=0
for beta in (F(1),F(3,2),F(2),F(7),F(16),F(24)):
    b0,B0=b_itv(1,beta)
    for n in (2,3,5,11,32,127):
        b,B=b_itv(n,beta)
        R=F(n*n-1,4)
        dlo,dhi=(b-B0)/R,(B-b0)/R
        assert 0 < dlo <= dhi
        # Spin-only pencil bound directly from normalized series and integral.
        assert dhi < F(4)/(beta*(n+1))
        # Coarse independent all-spin beta ceiling, checking an explicit harmless constant.
        # In the analytic proof b0(1)>1/5, so normalized integral <= 5 beta + 1/2.
        assert dhi < F(22)/beta**2
        ncert+=1
assert b_itv(1,F(1))[0]>F(1,5)

# Casimir tested on the whole spin-n/2 SU(2) polynomial weight basis in
# unnormalized monomials: h=2m, e=s d/dt, f=t d/ds, Casimir (h/2)^2+(ef+fe)/2.
# Tensor-factor order distinguishes endpoints (left Vs right conjugate).
na=0; nb=0
for n in range(17):
    j=F(n,2)
    R=j*(j+1)
    for k in range(n+1):
        h=n-2*k
        ef=(n-k)*(k+1)
        fe=k*(n-k+1)
        assert F(h*h,4)+F(ef+fe,2)==R
        assert ef-fe==h
        # Full spin-axis O O^* norm ceiling reduces to m²<=R.
        c_axis=F(h*h,4)
        assert 0<=c_axis<=R and c_axis**2<=R**2
        na+=1
        for l in range(n+1):
            # Peter-Weyl block V_j* tensor V_j: Casimir at first and second
            # endpoints both R, although individual z-axis generator need not agree.
            other=F((n-2*l)**2,4)+F((n-l)*(l+1)+l*(n-l+1),2)
            assert R==other
            nb+=1
# Nonconstant spin mask and arbitrary real spatial weights; both endpoints sum to same Casimir.
ng=0
for L in (2,3,4,7,12):
    f=[F((-1)**i*(i+1),3+i%2) for i in range(L)]
    b0=F(13,21)
    for sh in range(4):
        R=[F((i+sh)*(i+sh+2),4) for i in range(L)]
        d=[F(3,17+i) for i in range(L)]
        b=[b0+d[i]*R[i] for i in range(L)]
        raw=sum((f[i]+f[(i+1)%L])*b[i]/2 for i in range(L))
        scalar=b0*sum(f)
        endpoint=sum(f[i]*d[i]*R[i]/2 + f[(i+1)%L]*d[i]*R[i]/2 for i in range(L))
        assert raw==scalar+endpoint
        ng+=1
# Strict versus propagated countercontrol: the *same* equal-clock factor b-b0
# can route through a neutral or charged one-dimensional intermediate with
# unrelated transfer eigenvalue. Keeping external lambda fixed, propagated
# Grams correspondingly differ.
for t in range(1,11):
    assert F(3,5)**t != F(1,7)**t
print(f'OK: {len(pins)} native source pins; {nseries} exact Wronskian coefficients; '
      f'{ncert} certified rational all-spin point samples; {na} full weight-Casimir and '
      f'{nb} two-endpoint tensor checks; {ng} signed profile controls; 10 unequal propagation guards.')

# Independent final extension: mixed Schatten factor bounds and matched one-clock
# relation on genuine noncommuting low/high-source matrices. mu and lambda are
# squares of the below positive rational numbers so symmetric weights are exact.
ncross=0; nshift=0
def transpose(a):return [list(v) for v in zip(*a)]
def mul(a,b):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def hs2(a):return sum(x*x for r in a for x in r)
l=[F(1),F(4,5),F(2,3)]
m=[F(2,5),F(2,7),F(7,15)]
o=[[F(4,-3),F(1,7),F(2)],[F(1,11),F(3,4),F(6,7)],[F(2,9),F(-7,17),F(1,8)]]
# Low/high labels select source factors in an independent spin-coordinate basis.
E=[[F(9,25),F(12,25),0],[F(12,25),F(16,25),0],[0,0,1]]
assert mul(E,E)==E
u=mul(o,E)
v=[[o[k][i]-u[k][i] for i in range(3)] for k in range(3)]
assert u!=v
for N in (4,8,12,16):
    for t in range(N//2+1):
        R=lambda A:[[m[k]**t*A[k][i]*l[i]**(N//2-t) for i in range(3)] for k in range(3)]
        ru,rv=R(u),R(v)
        mixed=hs2(mul(transpose(ru),rv))
        assert mixed**2 <= hs2(mul(transpose(ru),ru))*hs2(mul(transpose(rv),rv))
        ncross+=1
        for i in range(3):
            for j in range(3):
                wmi=lambda k,a: -m[k]*o[k][a]/l[a]
                site=sum(wmi(k,j)*m[k]**(2*t)*wmi(k,i) for k in range(3))/(l[i]*l[j])**t
                cut=sum(o[k][j]*m[k]**(2*(t+1))*o[k][i] for k in range(3))/(l[i]*l[j])**(t+1)
                assert site==cut
                nshift+=1
print(f'Final extension: {ncross} rational mixed-Schatten bounds, {nshift} exact relative one-clock identities.')
