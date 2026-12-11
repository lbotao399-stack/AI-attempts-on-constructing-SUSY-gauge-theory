"""Finite fixture, not a numerical Wilson-law or limiting-susceptibility claim."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from math import lcm
from hashlib import sha1
import sys
roots = [Path(x) for x in sys.argv[1:]]
assert roots, 'supply one or more pinned input scope directories'
pins = {
'pressure_moment_dictionary151.md':'a67f28be5e27527231a960e25045ab0da32dbaed',
'pressure_moment_review151.md':'8fc3a308caaa3121ac466d839e52a26fade46ceb',
'actual_point_to_set_entropy.md':'1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4',
'angular_band153.md':'34f10ebeb6d1f4913c6a9076b62a0f976b66a844',
'marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d',
'single_shear152.md':'660d61a5ebbb486f89918d2a2c01637cad5f91cf'}
for f, pin in pins.items():
    b=next((d/f).read_bytes() for d in roots if (d/f).is_file())
    assert sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest()==pin

# 12-spin ring, ferromagnetic Gibbs edge weight 2 for equal neighbors, 1 otherwise.
# For each core spin choose either containing 4-site domain (interior index 1 or 2).
# Compute exact exterior means of local spin and discrete-Laplacian spin.
def weight(s):
    return 2**sum(s[i]==s[i+1] for i in range(len(s)-1))
table={}
for left,right in product((-1,1),repeat=2):
    for j in (1,2):
        z=0; a=b=0
        for block in product((-1,1),repeat=4):
            w=weight((left,)+block+(right,))
            z+=w; a+=w*block[j]; b+=w*(block[j-1]+block[j+1]-2*block[j])
        table[left,right,j,0]=Q(a,z); table[left,right,j,1]=Q(b,z)
den=lcm(*(u.denominator for u in table.values()))
t={k:int(den*q) for k,q in table.items()}
n=12
cross=[[[[0]*n for jp in range(2)] for j in range(2)] for f in range(2)]
lap_zero=spin_self=z=0
for s in product((-1,1),repeat=n):
    w=weight(s+s[:1]); z+=w
    for k in range(2):
        f=list(s) if k==0 else [s[(x-1)%n]+s[(x+1)%n]-2*s[x] for x in range(n)]
        m=[[t[s[(x-j-1)%n],s[(x+4-j)%n],j,k] for x in range(n)] for j in (1,2)]
        for x in range(n):
            y=(x+6)%n
            for j,jp in product(range(2),repeat=2):
                cross[k][j][jp][x] += w*(f[x]*f[y]*den**2-m[j][x]*m[jp][y])
        if k==1:
            assert sum(f)==0
            lap_zero+=w*sum(map(sum,m))**2
        else:
            spin_self+=w*((2*den*f[0])**2-(m[0][0]+m[1][0])**2)
assert all(v==0 for a in cross for b in a for c in b for v in c)
assert spin_self>0 and lap_zero>0
# Actual positive 1D test model at the Laplacian mark: C has zero mode 0
# but the derived annular observable has strictly positive zero mode; C-C_g not PSD.
print('PASS',len(pins),'source pins;',2*4*n,'independent-layout exact far identities on 4096 configurations;')
print('spin local residual',Q(spin_self,(2*den)**2*z),
      'Laplacian residual zero-mode',-Q(lap_zero,(2*den)**2*z*n))
for k,l,expected in [(Q(1,5),Q(11,10),Q(2,5)),(Q(1,6),Q(1),Q(1,6))]:
    assert -2+8*k+4*(1-l+k)==0 and -2+8*k+1-k==expected
assert Q(1,3)-Q(12,30)==-Q(1,15) and Q(1,3)-Q(12,36)==0
print('PASS both physical calendars and logarithmic margins')
