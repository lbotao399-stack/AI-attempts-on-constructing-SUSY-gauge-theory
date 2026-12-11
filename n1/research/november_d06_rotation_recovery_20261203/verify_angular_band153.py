"""Exact finite-support checks; physical estimates and native dynamics are not executed."""
from itertools import permutations, product, combinations
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
import sys

root=Path(sys.argv[1])
pins={'single_shear152.md':'660d61a5ebbb486f89918d2a2c01637cad5f91cf','smeared_transmission152.md':'6477cbb79e9d750b019c049837e52a179d270468','axial_marked_torque151.md':'a06fb27785fb63666c5590652f2e9242ba9b5357','marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d','pressure_moment_dictionary151.md':'a67f28be5e27527231a960e25045ab0da32dbaed','near_angular_window.md':'42dd68ec970da91dcce4d638c9515416465b43cd'}
for file,h in pins.items():
    s=(root/file).read_bytes()
    assert sha1(b'blob '+str(len(s)).encode()+b'\x00'+s).hexdigest()==h
A=range(4)
def eps(perm):
    return (-1)**sum(perm[i]>perm[j] for i,j in combinations(A,2))
gp=[(perm,sign) for perm in permutations(A) for sign in product((-1,1),repeat=4)
    if eps(perm)*sign[0]*sign[1]*sign[2]*sign[3]==1]
assert len(gp)==192
cases=nonzero=0
for p in [(1,2,3,4),(1,1,1,1),(2,0,0,0),(1,-3,3,0),(0,0,0,0),(2,1,1,2),(-1,2,-4,7)]:
    O=[tuple(s[k]*p[t[k]] for k in A) for t,s in gp]
    H=sum(z**4 for z in p)-F(sum(z*z for z in p)**2,2)
    # Verify proper average does kill product p0 p1 p2 p3 at this degree.
    assert sum(a*b*c*d for a,b,c,d in O)==0
    for x in ((1,2,1,0),(3,-1,4,2),(-2,5,-1,6),(0,2,3,-4)):
        for i,j in permutations(A,2):
            for deg in (1,2,3,4,5):
                tor=sum(sum(v[k]*x[k] for k in A)**(deg-1)*(v[j]*x[i]-v[i]*x[j]) for v in O)
                # degree-four is 6 times the normalized Taylor torque; RHS = (source)/12 * H
                expect=F(192*6,12)*(x[i]*x[j]**3-x[j]*x[i]**3)*H if deg==4 else 0
                assert tor==expect, (p,x,i,j,deg,tor,expect)
                nonzero+=tor!=0; cases+=1
def sym(i,n):return i if i<n//2 else i-n
# Torus Fourier support, plane covariance transform using exact character orthogonality (Walsh sign
# arithmetic at a prime supporting primitive N-th roots); direct sum checks both normalizations.
PR=97; planes=list(combinations(A,2)); checks=0
for N,omega in [(4,22),(8,33)]:
    assert pow(omega,N,PR)==1 and pow(omega,N//2,PR)!=1
    pts=list(product(range(N),repeat=4))
    c=[F(sum(h[i]==h[j]==0 for i,j in planes),N**2) for h in pts]
    ks=pts if N==4 else [(0,0,0,0),(1,0,0,0),(0,3,2,0),(2,3,4,0),(1,1,1,1),(0,0,1,4)]
    for k in ks:
        z=sum(v.numerator*pow(v.denominator,-1,PR)*pow(omega,sum(k[t]*h[t] for t in A)%N,PR) for h,v in zip(pts,c))%PR
        supp=sum(all(k[t]==0 for t in A if t not in ss) for ss in planes)
        assert z==supp; checks+=1
# Triangle sharp cardinality for the entire rank-two union: origin, axis, exactly-two support.
for K in range(1,16):
    ctr=sum(sum(bool(z) for z in p)<=2 for p in product(range(-K,K+1),repeat=4)) if K<6 else None
    if ctr is not None: assert ctr==1+8*K+24*K*K
    # Nonzero positive H4 signal for large-radius disk with six sheet multiplicities, NOT assumed
    # continuum exact grid angular integration. Exact discrete point sums.
    s=0
    for i,j in planes:
        for x,y in product(range(-K,K+1),repeat=2):
            if x*x+y*y>K*K:continue
            p=[0]*4;p[i]=x;p[j]=y
            s+=2*sum(z**4 for z in p)-sum(z*z for z in p)**2
    assert s>0
print(f'PASS: {len(pins)} pinned inputs; {cases} exact proper-orbit torque checks ({nonzero} nonzero); {checks} exact modular DFT comparisons; 15 occupied-disk quartic controls.')
