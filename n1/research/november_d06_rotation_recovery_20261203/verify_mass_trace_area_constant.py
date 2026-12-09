"""Exact check: reduce the isotropic area constant to a positive multinomial series."""
from fractions import Fraction as F
from math import factorial, pi

# A,B,C positive/negative step counts by axis. Random relative ordering within a
# fixed count class gives E(area_xy^2)=A*B/3 (see derivation accompanying report).
def nth_area2(n):
    if n % 2:
        return 0
    m=n//2
    numerator = 0
    fact=[factorial(i) for i in range(m+1)]
    fn=factorial(n)
    for A in range(1,m):
        for B in range(1,m-A+1):
            C=m-A-B
            ways=fn//(fact[A]*fact[B]*fact[C])**2
            numerator+=ways*A*B
    assert numerator%3==0
    return numerator//3

def direct_area2(n):
    states={(0,0,0):(1,0,0)}
    for _ in range(n):
        nxt={}
        for (x,y,z),(count,s1,s2) in states.items():
            for dx,dy,dz in ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)):
                pos=(x+dx,y+dy,z+dz)
                inc=x*dy
                old=nxt.get(pos,(0,0,0))
                nxt[pos]=(old[0]+count,old[1]+s1+inc*count,old[2]+s2+2*inc*s1+inc**2*count)
        states=nxt
    return states.get((0,0,0),(0,0,0))[2]

for n in range(18):
    assert direct_area2(n)==nth_area2(n)
N=180
lo=sum(F(nth_area2(n),4*8**n) for n in range(0,N+1,2))
# A*B/3 <= n^2/48: number of closed paths <= 6^n.
j=N+1;r=F(3,4)
tail=r**j*(j*j/(1-r)+2*j*r/(1-r)**2+r*(1+r)/(1-r)**3)/192
hi=lo+tail
print("Exact path DP vs shuffled area verified at every length 0..17.")
print("s =",format(float(lo),'.16g'),"with certified lower-series truncation width",float(tail))
print("D8 =",float(lo)**2/(140*pi**4),"D5 =",3*float(lo)**2/(20*pi**2))
