"""Exact finite cubical homology over F2; this does not measure physical seam moments."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from hashlib import sha1
import sys
roots=[Path(d) for d in sys.argv[1:]]
for file,pin in {
'adjoint_annuli153.md':'992c4b16b3f5bd741cbf2dfab8d732aa2d8a4a05',
'odd_pressure_transport153.md':'66cf30e2b90a9f0f877fa3d331289f781f9d8d7a',
'adjoint_odd_cross153.md':'880b4bfc2abba388c44edeeebc2555239559fe1c',
'smeared_transmission152.md':'6477cbb79e9d750b019c049837e52a179d270468',
'annular_pressure_band154.md':'5fc5e014931017c6fd802df89044d55f3f7d747c'}.items():
    data=next((d/file).read_bytes() for d in roots if (d/file).exists())
    assert sha1(b'blob '+str(len(data)).encode()+bytes([0])+data).hexdigest()==pin

def homology(n, holes, mode):
    def inside(p,axes,s,size):
        return all((s[i] <= p[i] < s[i]+size) if axes>>i & 1
                   else (s[i]<p[i]<s[i]+size) for i in range(4))
    def keep(p,axes):
        t=any(inside(p,axes,s,z) for s,z in holes)
        return (mode=='whole') or (t if mode=='relative' else not t)
    cells=[{} for i in range(5)]
    for p in product(range(n),repeat=4):
        for mask in range(16):
            if keep(p,mask):
                a=cells[mask.bit_count()]
                a[p,mask]=len(a)
    rk=[0]
    for j in range(1,5):
        piv={}
        for p,mask in cells[j]:
            z=0
            for i in range(4):
                if mask>>i&1:
                    plus=list(p); plus[i]=(plus[i]+1)%n
                    for v in (p,tuple(plus)):
                        row=cells[j-1].get((v,mask^(1<<i)))
                        if row is not None: z^=1<<row
                        else: assert mode=='relative'
            while z:
                i=z.bit_length()-1
                if i not in piv: piv[i]=z;break
                z ^=piv[i]
        rk.append(len(piv))
    rk.append(0)
    return tuple(len(cells[i])-rk[i]-rk[i+1] for i in range(5))
for n,holes in [(4,[((0,0,0,0),2)]),
                (5,[((0,0,0,0),2),((3,3,2,2),1)]),
                (6,[((0,0,0,0),2),((3,3,3,3),2),((3,0,0,0),1)])]:
    assert homology(n,holes,'whole')==(1,4,6,4,1)
    assert homology(n,holes,'relative')==(0,0,0,0,len(holes))
    assert homology(n,holes,'exterior')==(1,4,6,3+len(holes),0)
    print('whole/relative/exterior F2 ranks passed',n,len(holes))
for center in range(13):
    rstar=4**center
    # gamma=1/2, tail exponent d=2 on four-adic subprogression (two dyadic classes).
    total=sum(min(Q(4**j,rstar)**4,Q(rstar,4**j)**2)/2**j for j in range(25))
    assert total < Q(4,2**center)
for denom in range(2,31):
    for num in range(1,3*denom):
        g=Q(num,denom)
        assert -2+g+(8+g)/5==(6*g-2)/5
        assert ((-2+g+(8+g)/5)>0)==(g>Q(1,3))
print('PASS 5 pins, 9 homology ranks, 13 finite multiscale sums and positive threshold')
