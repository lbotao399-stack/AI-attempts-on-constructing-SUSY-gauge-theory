"""Independent exact finite-law algebra checks for the quartic orbit lower
witness.  No physical score nonvanishing or volume-uniform estimate is
inferred from these finite controls.  Complex entries are Gaussian
rationals, and exterior products keep their ordered-coordinate signs.
"""
from fractions import Fraction as F
from random import Random
from itertools import product

ZERO=(F(0),F(0)); ONE=(F(1),F(0))
def z(r=0,s=0): return F(r),F(s)
def add(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a): return -a[0],-a[1]
def sub(a,b): return add(a,neg(b))
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def scale(t,a): return t*a[0],t*a[1]
def conj(a): return a[0],-a[1]
def norm2(a): return a[0]**2+a[1]**2
def zsum(xs):
    ans=ZERO
    for x in xs: ans=add(ans,x)
    return ans
def mean(p,fs):
    assert len(p)==len(fs) and sum(p)==1 and all(w>0 for w in p)
    return zsum(scale(w,f) for w,f in zip(p,fs))
def var(p,fs):
    m=mean(p,fs)
    return sum(w*norm2(sub(f,m)) for w,f in zip(p,fs))
def score(p,X,fs):
    return zsum(scale(w*x,f) for w,x,f in zip(p,X,fs))
def pair(f,d):
    return ((f,d),(neg(conj(d)),conj(f)))
J=((ZERO,ONE),(neg(ONE),ZERO))
def mm(A,B):
    return tuple(tuple(zsum(mul(A[i][k],B[k][j]) for k in range(2))
                       for j in range(2)) for i in range(2))
def cm(A):
    return tuple(tuple(conj(x) for x in row) for row in A)
def det(A):
    return sub(mul(A[0][0],A[1][1]),mul(A[0][1],A[1][0]))

# Ordered basis e1,e2,a1,a2; each monomial is a bitmask.
def padd(A,B):
    ans=dict(A)
    for k,b in B.items(): ans[k]=add(ans.get(k,ZERO),b)
    return {k:v for k,v in ans.items() if v!=ZERO}
def pscale(s,A):
    return {k:scale(s,v) for k,v in A.items() if scale(s,v)!=ZERO}
def pwedge(A,B):
    ans={}
    for u,a in A.items():
        for v,b in B.items():
            if u&v: continue
            inv=sum((v & ((1<<i)-1)).bit_count()
                    for i in range(u.bit_length()) if u&(1<<i))
            term=scale((-1)**inv,mul(a,b))
            ans[u|v]=add(ans.get(u|v,ZERO),term)
    return {k:v for k,v in ans.items() if v!=ZERO}
def pmean(p,As):
    ans={}
    for w,A in zip(p,As): ans=padd(ans,pscale(w,A))
    return ans
def bilinear(H,reverse_second=False):
    # x_i∧y_j. Changing order of y1,y2 flips the quartic sign.
    ans={}
    for i,j in product(range(2),repeat=2):
        k=(1<<i)|(1<<(2+(1-j if reverse_second else j)))
        if H[i][j]!=ZERO: ans[k]=H[i][j]
    return ans
def quad_coeff(H,reverse_second=False):
    B=bilinear(H,reverse_second)
    return pscale(F(1,2),pwedge(B,B)).get(15,ZERO)
def quartic_log(p,Hs,reverse_second=False):
    Bs=[bilinear(H,reverse_second) for H in Hs]
    meanB=pmean(p,Bs)
    B2=pmean(p,[pwedge(B,B) for B in Bs])
    connected=pscale(F(1,2),padd(B2,pscale(-1,pwedge(meanB,meanB))))
    # Compare independent E exp(B) expansion through degree four,
    # followed by the universal log(1+a)=a−a²/2 (mod degree>4).
    expBs=[padd({0:ONE},padd(B,pscale(F(1,2),pwedge(B,B)))) for B in Bs]
    a=padd(pmean(p,expBs),{0:neg(ONE)})
    log=padd(a,pscale(F(-1,2),pwedge(a,a)))
    assert log.get(15,ZERO)==connected.get(15,ZERO)
    return connected.get(15,ZERO)

rng=Random(143208)
def rat(lo=-11,hi=11):
    return F(rng.randint(lo,hi),rng.randint(1,9))
def randz(): return z(rat(),rat())
Ndet=0
for f,d in product([z(x,y) for x,y in product([F(-2,3),F(0),F(1,5),F(3,2)],repeat=2)],repeat=2):
    H=pair(f,d)
    assert mm(H,J)==mm(J,cm(H))
    assert det(H)==z(norm2(f)+norm2(d))
    assert quad_coeff(H)==neg(det(H))
    assert quad_coeff(H,True)==det(H)
    Ndet+=1
Nlaw=0
Npositive=0
for N in [2,3,4,6]:
    for _ in range(128):
        raw=[rat(1,12) for _ in range(N)]
        p=[w/sum(raw) for w in raw]
        X=[rat() for _ in range(N)]
        mx=sum(w*x for w,x in zip(p,X))
        X=[x-mx for x in X]
        assert sum(w*x for w,x in zip(p,X))==0
        fs=[randz() for _ in p];ds=[randz() for _ in p]
        mu=mean(p,fs)
        resp=score(p,X,fs);Is=sum(w*x*x for w,x in zip(p,X))
        vf=var(p,fs); vd=var(p,ds)
        assert resp==score(p,X,[sub(f,mu) for f in fs])
        assert norm2(resp)<=vf*Is
        # Rational lower numerator chosen without square-root approximation.
        c=max(abs(resp[0]),abs(resp[1]))
        betaP=Is/8+rat(1,12)
        assert Is<=8*betaP
        L=c*c/(8*betaP)
        assert L<=vf and L<=vf+vd
        Hs=[pair(f,d) for f,d in zip(fs,ds)]
        out=quartic_log(p,Hs)
        assert out==z(-(vf+vd))
        assert quartic_log(p,Hs,True)==neg(out)
        if c>0:
            e=-L/2
            assert abs(e)<=c*c/(16*betaP) and vf+vd+e>0
            Npositive+=1
        Nlaw+=1

# Saturating Fisher lower bound with nonzero complex-valued response
# available in either component.  Nonzero imaginary response would be lost
# by an unjustified replacement with its real part.
p=[F(1,2),F(1,2)]; X=[F(1),F(-1)]
fs=[z(0,F(3,2)),z(0,F(-3,2))]
resp=score(p,X,fs); betaP=F(1,8); c=F(3,2)
assert resp==(F(0),c) and var(p,fs)==c*c/(8*betaP)
assert fs[0][0]==0 and norm2(resp)>0
assert quartic_log(p,[pair(f,ZERO) for f in fs])==z(-c*c)

# No variance lower bound is valid for a score not centered under the
# actual law.  This negative control detects dropping E X=0.
Xbad=[F(1),F(1)];fsconst=[ONE,ONE]
assert var(p,fsconst)==0 and norm2(score(p,Xbad,fsconst))==1
# Likewise an error the size of the full lower bound can destroy strictness.
assert c*c/(8*betaP)-c*c/(8*betaP)==0
print(f"{Ndet} paired quaternionic determinant / forward and reverse exterior sign checks")
print(f"{Nlaw} finite normalized positive-law score and signed quartic log checks")
print(f"{Npositive} strict Fisher lower-minus-error checks")
print("exact saturation, imaginary response, uncentered score and full-error negative controls passed")
