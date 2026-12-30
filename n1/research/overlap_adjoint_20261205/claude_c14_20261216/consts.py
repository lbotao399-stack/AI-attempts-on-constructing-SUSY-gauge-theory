from fractions import Fraction as F
q=F(97,98)
# a_k=(1+2k) q^(k-1)/7 ; |B_k|<=2(4k+1)^4
A=sum(F(1+2*k)*q**(k-1)/7 for k in range(0,6000)); print("A ~",float(A), " closed form", float(F(1,7)/q*(1/(1-q)+2*q/(1-q)**2)))
rho=sum(F(1+2*k)*q**(k-1)/7*2*(4*k+1)**4 for k in range(0,6000)); print("||rho||_1 <=",float(rho))
cF=F(1,2)+A/4; print("c_F=1/2+A/4 =",float(F(1,2)+F(1,7)/q*(1/(1-q)+2*q/(1-q)**2)/4))
import math
print("3/pi^2=",3/math.pi**2," 20/(9pi^2)=",20/(9*math.pi**2)," 27/5-4=",27/5-4, " 4pi^2/3=",4*math.pi**2/3)
