from math import *
g=2**-0.5; RF=2*asin(1/120); k0=6
x=k0*tan(RF); es=2*x/(1-x); ep=es+2*sin(RF); cp=ep*g/(g-ep)
print("x=%.6f eps*=%.6f eps'=%.6f c'=%.5f"%(x,es,ep,cp))
print("24*sqrt2*c' =%.4f"%(24*sqrt(2)*cp))
print("9pi^2/5=%.5f  Mmin=4800*9pi^2/5=%.1f"%(9*pi**2/5,4800*9*pi**2/5))
print("3/(4800 pi^2)=%.4e ; Mmin*3/(4800pi^2)=%.4f (=27/5)"%(3/(4800*pi**2),4800*9*pi**2/5*3/(4800*pi**2)))
print("plaquette deficit cap 1/28800=%.4e ; 6/28800=1/%.0f"%(1/28800,28800/6))
