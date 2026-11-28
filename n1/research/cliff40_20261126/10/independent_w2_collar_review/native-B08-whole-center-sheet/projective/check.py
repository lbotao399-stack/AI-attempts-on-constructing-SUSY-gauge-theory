from fractions import Fraction as F
dmin,dmax=F(1,10**7),F(2,10**7)
p0=F(160,2**24)
rho=864*100*8*dmax
L=F(15,16)**2*(1-rho); U=1/(1-rho)
p=3-U/L*(F(3,4)+3*p0)
# Uniform actual source norm ≤2e-8, using pinned clover polynomials and d range by angle comparison.
delta=F(1,2**67)
b=F(2,10**8); e=48*delta
m=F(112,10**25) # below certified raw native mark 1.12131e-23
gap=F(102)
markerr=gap*e*(2*b+e) + b*b*gap*gap*16*delta
# Global same-center signed density comparison; no new Fock physics approximation.
V=18**4
logerr=(32*6*V + 2*6*V*102*16)*delta
assert logerr < F(1,2**35)
dens=2*logerr
err=markerr/m+dens*(1+markerr/m)
ans=(p-3*err-136*delta*(1+err))/(1+err)
assert ans>F(13,10)
print(dict(chord=float(delta),chart_d=[float(dmin),float(dmax)],base_ratio_min=float(p),
           relative_absolute_mark_delta=float(err),int_ratio_min=float(ans),
           competing_threshold=1.0003256162))
from itertools import product, combinations
N=18
def sh(x,i,s):
    z=list(x);z[i]=(z[i]+s)%N;return tuple(z)
def s1(x): return int(x==1)-int(x==17)
def s2(x): return int(x==0)-int(x==17)
def lk(x,i): return s1(x[0])*s2(x[1])*s1(x[2]) if i==1 else 0
def arglist(x,i,j):
    b=((i,1),(j,1),(i,-1),(j,-1));out=[]
    for k in range(4):
        y=x; a=0
        for mu,sg in b[k:]+b[:k]:
            if sg==-1:y=sh(y,mu,-1)
            a+=sg*lk(y,mu)
            if sg==1:y=sh(y,mu,1)
        assert y==x and abs(a)<=2
        out.append(a)
    return out
counts=[]
for i,j in combinations(range(3),2):
    aa=[arglist(x,i,j) for x in product(range(N),repeat=3)]
    aa=[(a.count(1)-a.count(-1),a.count(2)-a.count(-2)) for a in aa]; assert all(u*v>=0 for u,v in aa)
    counts.append(sum(any(a) for a in aa))
assert counts==[12,0,12]
print("native clover supports",counts,"net sin(theta) and sin(2theta) coefficients sign-compatible sitewise")
assert ans > F("1.3370049")
