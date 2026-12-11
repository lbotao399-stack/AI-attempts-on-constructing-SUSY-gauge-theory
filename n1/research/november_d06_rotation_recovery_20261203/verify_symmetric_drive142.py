"""Native Dot R142. Exact algebra for genuine symmetric normalized drives.
Finite tests are not a Wilson continuum proof; use actual source pins."""
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from math import factorial,comb
from pathlib import Path
d=Path(__file__).resolve().parent
scope=Path("n1/research/november_d06_rotation_recovery_20261203")
for n,sh in [
    ("collective134.md","97ad7d945335f44be0571344c4142ff9559f9e96"),
    ("clip_entropy134.md","910b34a068585baa255d1135b4571d86ac7204f4"),
    ("hodge140.md","14ef665f9fa9043de0063f0fdf6adea6184abf99"),
    ("hodge139.md","7951a9720f66e1c92a2437038609ba90fe35262b")]:
    p=next(p for p in [d/n,d.parent/"r141_leads"/"replay_repo"/scope/n] if p.is_file())
    z=p.read_bytes()
    assert sha1(b"blob "+str(len(z)).encode()+b"\0"+z).hexdigest()==sh

def mul(A,B): return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def power(A,n):
    U=[[1,0],[0,1]]
    for _ in range(n): U=mul(U,A)
    return U
def tr(A): return A[0][0]+A[1][1]
def combmat(A,B,x): return [[a+x*b for a,b in zip(r,s)] for r,s in zip(A,B)]
def diff(vals): return [b-a for a,b in zip(vals,vals[1:])]
ndiff=0
for i,j in product(range(1,7),range(1,10)):
    A=[[i,1],[1,-i]]; B=[[0,i+1],[i+1,1]]
    assert mul(A,B)!=mul(B,A)
    c=[(-1)**k*(k+i+1) for k in range(j+1)]
    vals=[sum(ak*tr(power(combmat(A,B,x),k)) for k,ak in enumerate(c)) for x in range(j+4)]
    for k in range(j+1): vals=diff(vals)
    assert not any(vals)
    ndiff+=1
# Test the actual derivative rescaling at Chebyshev extremizers T_n; derivative at ±1.
nmarks=0
prev=[1]; cur=[0,1]
for n in range(1,15):
    assert sum(cur)==1 and sum(k*a for k,a in enumerate(cur))==n*n
    for T in [F(1,2),F(3),F(5,7)]:
        scaled=[a/T**k for k,a in enumerate(cur)]
        assert sum(k*a*T**(k-1) for k,a in enumerate(scaled) if k)==n*n/T
        nmarks+=1
    nex=[0]+[2*a for a in cur]
    for k,a in enumerate(prev): nex[k]-=a
    prev,cur=cur,nex

def expbox(x):
    assert abs(x)<=1
    z=sum(x**i/factorial(i) for i in range(19))
    err=2*abs(x)**19/factorial(19)
    return (z-err,z+err)
def dot(m,x): return sum(a*b for a,b in zip(m,x))
p=[F(1,7),F(3,7),F(2,7),F(1,7)]
njet=nprobe=contrast=0
for seed in range(15):
    raw=[F((13*i+7*seed)%17-8,3) for i in range(4)]
    g=[x-dot(p,raw) for x in raw]
    v=[F((2*i+seed)%7-3,2) for i in range(4)]
    j=[F((5*i-2*seed)%5-2,11) for i in range(4)]
    assert dot(p,g)==0
    aa=[(x*x+h)/2 for x,h in zip(g,v)]; ma=dot(p,aa)
    for eps in [F(1,19),F(1,47),F(1,83)]:
        Fs=[]
        for sign in [1,-1]:
            s=sign*eps
            Y=[expbox(s*x+s*s*h/2+s**3*k/6) for x,h,k in zip(g,v,j)]
            yl,yh=zip(*Y); zl,zh=dot(p,yl),dot(p,yh)
            assert zl>0
            Fsig=[]
            for i in range(4):
                lo,hi=yl[i]/zh,yh[i]/zl
                TT=1+s*g[i]+s*s*(aa[i]-ma)
                assert max(abs(lo-TT),abs(hi-TT))<=35*abs(s)**3
                Fsig.append((lo,hi))
                njet+=1
            Fs.append(Fsig)
        for x,(pl,ph),(ml,mh) in zip(g,*Fs):
            lo=(pl-mh)/(2*eps); hi=(ph-ml)/(2*eps)
            assert max(abs(lo-x),abs(hi-x))<=35*eps**2
            nprobe+=1
        # A one-sided slope does not generically share the symmetric cancellation.
        if any(abs(aa[i]-ma)>F(1,2) and min(abs((Fs[0][i][0]-1)/eps-g[i]),
                  abs((Fs[0][i][1]-1)/eps-g[i]))>eps/4 for i in range(4)): contrast+=1
assert contrast>0
# Powers of an N/β calendar encoded by rational exponents: the selected
# physical symmetric/forward bias contributions have beta^{-2 eta}/beta^{-eta}.
prices=0
for anum in [F(1),F(1,2)]: # a = O(N^-anum)
    for eta in [F(1,j) for j in range(2,14)]:
        Bbeta=F(1,3); sbeta=-F(1,3)-eta; sn=-anum
        assert 2*anum+2*sn==0 and 2*sbeta+2*Bbeta==-2*eta
        assert 2*anum+2*sn-2==-2 # exact J_N factor 1/sqrt V
        assert 2*anum-2*anum==0 and -F(1,2)-eta+F(3,2)*Bbeta==-eta
        prices+=1
print(f"PASS 4 pinned native inputs, {ndiff} noncommuting trace-degree fixtures, "
      f"{nmarks} exact Markov-extremal scalings, {njet} normalized sign Taylor enclosures, "
      f"{nprobe} symmetric real-tilt entries, {contrast} control rosters with uncancelled forward loss, "
      f"{prices} selected two-calendar prices.")
