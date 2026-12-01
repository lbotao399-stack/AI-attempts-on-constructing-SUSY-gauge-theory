"""Exact finite N42 source bounds; no gauge-law sampling."""
from fractions import Fraction as F
N=42; V=N**4; d=9*(V-1)
rc=F(1,10**11); r=rc/4; R=3*rc
lam=1-8820*rc; h=lam*F(4,441)
assert (24+16)*F(441,2)==8820
assert F(d+6,2)*(1-lam)/lam<F(5,4)
ell=169848*V*rc**2
assert 0<ell<1 and 1/((1-ell)*(F(1,21)-8*rc))<22
K=36*(lam*V)**3
assert 1<K<F(27,10)**49
assert F(27,6)*F(64,8)==36
assert 88*3==264
T=F(9*N*N,16)/lam*sum(64*i+F(16,i) for i in range(1,22))
X=6/(lam*V)
for p,caps in ((3,(76,28,F(21,10**17))),(6,(151,55,F(42,10**17)))):
    L=F(3*p,4)/lam
    A=(1+R)*(2*L+10*X)+128*(R+R*R)*p*(X+48/h)
    B=(1+R)*(2*L*(T+2/h)+10*X*T)+128*(R+R*R)*p*(X*T+F(48)/h*(T+2/h))
    prices=(4*A*F(25,6),6*A,B*r*r/2)
    assert all(x<cap for x,cap in zip(prices,caps))
    print(f"{p} planes: actual-source Gaussian envelope {float(A):.12g}")
    print("  core, outer, strip:",*(f"{float(x):.12g}" for x in prices))
print("exact action/mass reserve, cone-ball ratio, source and strip bounds: pass")
