from fractions import Fraction as F
A=(F(1,4),F(1,6)); B=(F(-1,8),F(-1,18)); M=(F(5,4),F(7,6))
g=F(16,75)
def E(*xs): return (prod(x[0] for x in xs)+prod(x[1] for x in xs))/2
def prod(xs):
   p=F(1)
   for x in xs: p*=x
   return p
def cen(x): return tuple(i-E(x) for i in x)
def check(R):
    s=tuple(-g*r for r in R)
    D_s=E(s); D_m=E(M); D_ms=E(M,s)
    N=E(A); N_s=E(A,s)
    N_m=E(B)+E(A,M); N_ms=E(B,s)+E(A,M,s)
    mixed=N_ms-(D_m*N_s+D_s*N_m+D_ms*N)+2*D_m*D_s*N
    assert mixed==-g*(E(cen(B),cen(R))+E(cen(A),cen(M),cen(R)))
    return D_s,N_s-N*D_s,mixed
R=(F(16,25),F(0))
p,n=check(R),check(R[::-1])
assert p==(F(-128,1875),F(-16,5625),F(8,3375))
assert n==(p[0],-p[1],-p[2])
print("negative body fixed, both normalized signs invert:",p,n)
