"""Exact finite pair, interval, true character and accounting checks. No claims from float spectra."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha1
from math import comb
import sys

here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
roots=([Path(sys.argv[1]),Path(sys.argv[1])/scope] if len(sys.argv)>1 else [])+[here,here.parent/'r144_leads/replay_repo'/scope]
pins={'majority_filter144.md':'b09ad564b18290551eb7f5c71b4dab076d420d54','ward_remaining144.md':'a5d5c39168f18c2c26eedb7a034864fe1b6e5e49','ward141.md':'39ee8a6a75d999ead31524edeff52e23edb398d1','ward_slow142.md':'101030f9bf6adcc7dce9a929df64f8cbfd9ba11a','ward_radial143.md':'19968dcd04c41c5cb153ebab174f652e394b979c','ward_locality_split142.md':'f50d2d14176a51ef8f130b0529c3809096e87ad4'}
for n,h in pins.items():
    assert any(sha1(b'blob '+str(len(s)).encode()+b'\0'+s).hexdigest()==h for p in roots if (p/n).is_file() for s in [(p/n).read_bytes()])

def plus(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def times(a,b):
    o=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):o[i+j]+=x*y
    return o
def ev(a,x):
    v=0
    for y in reversed(a):v=v*x+y
    return v
def poly(cs):
    d=len(cs);r=16*d;p=[1];hs=[[1]]+[[0] for _ in range(r)]
    for c in cs:
        a=[Q(1,4),-c/2,Q(1,4)]; b=plus([1],[-v for v in a])
        p=times(p,a)
        # h_j on prefix incl new b: h^{new}_j = h^{old}_j+b h^{new}_{j-1}
        for j in range(1,r+1):hs[j]=plus(hs[j],times(b,hs[j-1]))
    S=[0]
    for v in hs:S=plus(S,v)
    return times([1,-1],times(p,S))
def scalarS(cs,x):
    # independent convolution of probability masses for failures, exact.
    r=16*len(cs); probs=[Q(1)]+[Q(0)]*r
    for c in cs:
        a=(1-2*c*x+x*x)/4
        pay=[a*(1-a)**j for j in range(r+1)]
        probs=[sum(probs[j-i]*pay[i] for i in range(j+1)) for j in range(r+1)]
    return sum(probs)

nint=npair=nsmear=0
for cs in ([],[Q(1)],[Q(3,4)],[Q(31,32),Q(7,8)]):
    p=poly(cs);sq=times(p,p);d=len(cs);D=1+34*d
    assert len(p)-1==D and sum(abs(x) for x in p)<=2**D
    assert sum(abs(x) for x in sq)<=4**D and sum(sq)==0 and sum(j*x for j,x in enumerate(sq))==0
    for t in [Q(i,16) for i in range(33)]:
        s=scalarS(cs,t);f=ev(p,t)
        assert 0<=s<=1 and f==(1-t)*s
        if t<=Q(1,4):assert f>=Q(3,8)
        if 0<t<=1:assert t**(2*D)*abs(ev(p,1/t))<=2*(1-t)
        if t>=1:assert abs(f)<=t-1
        nint+=1
    # Finite rational examples of the generic two-arc identity (not substituting rational
    # cosines for the actual characters in the proof); d=0 at N=4l is the extreme guard.
    l=16;N=(4*D+2)*l if d else 4*l
    for q in (Q(1),Q(7,8),Q(2,3)):
        t=q**l;ker=lambda a:q**a+q**(N-a)
        raw=lambda shift:sum(x*ker((j+1)*l+shift) for j,x in enumerate(sq))
        k=t*ev(p,t)**2+q**(N-l)*ev(p,1/t)**2
        assert raw(0)==k and 0<=k<=5*t*(1-t)**2;npair+=1
        smear=(1+q)*(1+1/q)/4
        assert sum(raw(v-u) for u in (0,1) for v in (0,1))/4==k*smear
        assert k*smear<=128*(1-q**(l//2))**2*(q**(l//2)+q**(N-3*(l//2)));nsmear+=1

# Sparse cyclic group ring; no numerical root of unity and no assumption l divides N.
# For n=±i evaluate 4a_i(e^(2πinl/N)) in Q[T]/(T^N−1), with c_i=(T^{il}+T^{-il})/2.
nroot=0;nonint=0
for kN in (160,263,512,1025):
    for off in (0,2,28):
        N=2**kN+off
        for a in range(2,14):
            l=2**(kN-a);K=Q(N,l)
            m=2*((kN+(1 if off else 0)+3)//4)
            if K>=4*m+2:continue
            d=N//(256*l);D=1+34*d
            assert (d==0 and 4*l<=N) or (4*D+2)*l<=N
            assert 4**(5*D)<=N**3 if kN>=160 else True
            for i in range(1,d+1):
                for n in (-i,i):
                    num={}
                    for expo,sgn in [(0,1),((n+i)*l,-1),((n-i)*l,-1),(2*n*l,1)]:
                        key=expo%N;num[key]=num.get(key,0)+sgn
                    assert not any(num.values())
                    nroot+=1;nonint+=bool(N%l)
            assert (d+1)*256*l>N
assert nroot and nonint

print(f'{len(pins)} source blobs; {nint} exact positive/reciprocal/CDF polynomial interval checks; {npair} literal AP pairs and {nsmear} exact endpoint smears; {nroot} genuine cyclic signed roots incl {nonint} with nonintegral N/l; exact terminal budgets and guards.')
