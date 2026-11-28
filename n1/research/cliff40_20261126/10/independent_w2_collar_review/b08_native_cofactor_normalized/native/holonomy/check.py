from fractions import Fraction as F
from math import isqrt
N=36;V=N**4;Vs=N**3;r=6*V;L=153031680
assert 6*15<100 and Vs<2**16 and 24*F(11,4)*1000<2**17
# sharper choose e^(1/2) < 2 and 24 * 2 * 1000 < 2**16.
assert 24*2*1000<2**16 and 2**(13)==20**3+192
def upperLog(n):return (n-1).bit_length()
def cp(x):return (x+2)//3
A=upperLog(r)+cp(13*(r//2))+upperLog(4*N**4)
B=upperLog(r)+cp(13*(r-1))+L+33
k=(B-A)//5
E=min((max(A+4*j,B-j)+1,j) for j in range(k-1,k+3))
old=upperLog(r)+cp(13*(r-1))+L
assert old-E[0]>30_000_000 and E[1]>0
print(dict(original_n=N,L=L,holonomy_union_upper='2^33 h',omega_good_floor='h^2/(2N^2)',
  unregularized_Hprime_over_actual_signed_Z_exponent='2^'+str(E[0]),halo_exponent=E[1],
  prior_absolute_exponent='2^'+str(old),certified_binary_exponent_gain=old-E[0]))
