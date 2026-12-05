#!/usr/bin/env python3
"""High-precision Fourier diagnostic for the analytic holonomy obstruction."""
from math import comb
import mpmath as mp
def weight(theta,T):
 Wtot=mp.mpf(1)
 for ell in range(4):
  W=2*ell
  for j in range(T):
   u=mp.cos((2*mp.pi*(j+mp.mpf('0.5'))+theta)/T)
   E=mp.sqrt(1+W*W-2*W*u)
   Wtot*=((E+W-u)/(2*E))**(2*comb(3,ell))
 return Wtot
def main():
 for T in (2,4,6):
  with mp.workdps(100):
   N=256;xs=[2*mp.pi*j/N for j in range(N)]
   ys=[weight(x,T) for x in xs]
   print('AP extent',T)
   for k in (0,7,8,19,20,39,40):
    a=mp.fsum(y*mp.cos(k*x) for x,y in zip(xs,ys))/N
    scaled=a*((-1)*2**T)**k/mp.binomial(k+2,2)
    print(k,mp.nstr(a,12),mp.nstr(scaled,12))
if __name__=='__main__':main()
