from fractions import Fraction as F
from math import factorial,prod
x=F(347,1000);a=x**4/4
t4=x**8/factorial(4)**2/(1-x**4/(5*6)**2)
t6=x**12/factorial(6)**2/(1-x**4/(7*8)**2)
lo=(1-a/3-t4)**2
up=(1+a+t4)*(1+a/9+t4)
c=(up**2+lo**2)/2
delta=(up**2-lo**2)/2
D=F(1,4)+F(1456,1000)**2/2592
width=4*D*delta
ratio=(F(3,4)/delta)**2
eps=t6*(2+2*(a+t4)+t6)
paired=4*D*(up+eps)*eps
assert ratio>13500 and width<F(6472,10**6)
assert paired<F(119,10**13)
n=width**2*F(53,10)/(2*F(1,10**6)**2)
assert n<111000000
# Exact two unused-root moments given actual ||p||^2=v
for v in [F(0),F(1,3),F(1)]:
    assert (4*v*F(1,3)-1)/3==(4*v/3-1)/3
    assert (16*v*v*F(1,5)-12*v*F(1,3)+1)/5==(16*v*v/5-4*v+1)/5
def df(n):return prod(range(n,0,-2))
def moment(*abc):
    if any(j%2 for j in abc):return F(0)
    return F(prod(df(j-1) for j in abc),df(sum(abc)+1))
assert sum(moment(*(2 if i==j else 0 for i in range(3))) for j in range(3))==1
assert moment(2,2,4)==F(1,315) and moment(0,0,8)==F(1,9)
print("actual pointwise even likelihood bounds",float(lo),float(up))
print("control coefficient and correction width",float(c),float(width))
print("range-only correction sample bound ratio >13500")
print("absolute same-numerator truncation <1.19e-11")
print("99% target 1e-6 ideal iid correction bound <111000000 pairs (not baseline)")

