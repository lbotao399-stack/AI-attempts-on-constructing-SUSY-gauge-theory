from math import comb
from collections import defaultdict
from pathlib import Path
from fractions import Fraction as Q
exec(Path('ifleft74-tilt-tensor/coeff.py').read_text())
Lmax=6; D=12
P=[{0:Q(1)},{1:Q(1)}]
for l in range(1,Lmax):
 w=defaultdict(Q)
 for t,k in P[l].items():w[t+1]+=Q(2*l+1,l+1)*k
 for t,k in P[l-1].items():w[t]-=Q(l,l+1)*k
 P.append(dict(w))
leg=[]
for J in range(Lmax+1):
 polys=defaultdict(Q)
 for a,c in P[J].items():
  for r in range(a+1):
   for i in range(a-r+1):
    for j in range(Lmax-a+1):
     d=r+2*(i+j)
     polys[d,r,a-r]+=c*2**r*comb(a,r)*comb(a-r,i)*(-1)**i*comb(Lmax-a,j)
 leg.append(polys)
# One line per actually nonzero directed Bernstein coefficient at actual junction.
# For southern hemisphere use reflection parity z^l*z^H (the harmonic terms all share it).
lines=['struct GW {int d,l,j,h,par; I w;};','vector<GW> Gweights(){return {']
N=0
for l in range(Lmax+1):
 for j in range(Lmax+1):
  for h,(ell,n,p) in enumerate(H):
   if not abs(l-j)<=ell<=l+j or (l+j+ell)%2:continue
   power=[Q(0)]*(D+1)
   for (d,r,w),A in leg[j].items():
    if not A:continue
    s=sum(a*b*m((u+r,v,q+w+z)) for (u,v,q),a in p.items() for z,b in P[l].items())
    power[d]+=A*s
   par=(l+next(iter(p))[2])%2
   assert all((l+t[2])%2==par for t in p)
   for d in range(D+1):
    b=sum(power[k]*Q(comb(d,k),comb(D,k)) for k in range(d+1))*(2*l+1)*(2*j+1)
    if not b:continue
    N+=1
    lines.append('{'+','.join(map(str,(d,l,j,h,par)))+f',root({qi(n)})*{qi(b)}'+'},')
lines+=['};}']
Path('ifleft74-tilt-tensor/continuum.inc').write_text('\n'.join(lines)+'\n')
print('sparse actual junction Bernstein slots',N)
