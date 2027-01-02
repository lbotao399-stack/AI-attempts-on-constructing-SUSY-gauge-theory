"""Exact rational checks of the three-interval majorant; not a physical RG simulation."""
from fractions import Fraction as Q
# Choose L=2^32 so all eta-powers (eta=1/32) integral.
L=2**32
lin_plus=4
lin_pair=Q(4,L)
vpow=2**24
assert Q(lin_plus*vpow,L)==Q(1,64) # L^(-3/16)
assert lin_pair*vpow==Q(1,64)
assert Q(lin_plus,L)<Q(1)
# Representative normalized late source and arbitrary existing joined coefficient.
for N in (20,37,72):
    u=N//2
    r=u//2
    # The proof works for every positive H0 with ρ a_s tiny.
    H0=Q(1,2**100)
    p=Q(7)
    U=D=Q(0)
    for j in reversed(range(u,N)):
        H=H0*Q(1,L**(j+1))
        U=lin_plus*U+p*H
        D=lin_pair*D+p*(1+U)**2
        assert U<=8*H0*Q(1,L**j)
        assert D<=8
    U*=4;D*=4
    for j in reversed(range(r,u)):
        omega1=Q(1,vpow**(u-j-1))
        H=H0*Q(1,L**(j+1))
        oldU=U
        U=lin_plus*U+p*H*omega1
        D=lin_pair*D+p*(omega1+oldU)**2
        omega=Q(1,vpow**(u-j))
        assert U<=32*H0*Q(1,L**j)*omega
        assert D<=64*vpow*omega
    omega_r=Q(1,vpow**(u-r))
    W=omega_r+U
    for j in reversed(range(r)):
        oldW=W
        # After r the singleton uses L^eta=2, not L^(2eta)=4.
        W=2*W
        D=lin_pair*D+p*oldW**2
        A=omega_r*4**(r-j)
        assert W<=2*A
        assert D<=64*vpow*A
    assert W+D<=(2+64*vpow)*Q(1,2**(8*u))
print("Exact three-interval scalar recurrence checks passed.")
