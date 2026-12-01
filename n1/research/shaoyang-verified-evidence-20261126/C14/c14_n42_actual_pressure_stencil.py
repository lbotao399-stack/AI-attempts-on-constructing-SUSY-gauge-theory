"""Directed same-beta original signed-pressure stencil at symbolic ultraweak g."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(1,str(Path(__file__).resolve().parent.parent / "B08"))
from ward_finite_tree_interval import iv, F, rational_pi, as_iv, taylor_sin_cos
from itertools import combinations_with_replacement
from math import factorial

iv.dps=46
N=42; V=N**4; h=as_iv(F(1,10368))
def logratio(b,a):
    q=(b-a)/(b+a)
    assert abs(q).b<iv.mpf('0.01')
    # log(b/a)=2 atan_h(q): degrees 1,3,5,7, tail ≤2 |q|^9/[9(1-q²)].
    q2=q*q
    out=2*q*(1+q2/3+q2**2/5+q2**3/7)
    return out+iv.mpf(['-3e-18','3e-18'])
pi=rational_pi()
def trigs(j):
    s,c=taylor_sin_cos(pi*j/N); return 1-c,s*s
sp=[trigs(2*j) for j in range(N//2+1)]
tm=[trigs(2*j+1) for j in range(N//2)]
count=0; left=iv.mpf(0); right=iv.mpf(0)
for js in combinations_with_replacement(range(len(sp)),3):
    mult=6
    for j in set(js):mult//=factorial(js.count(j))
    mult*=2**sum(0<j<N//2 for j in js)
    W=sum(sp[j][0] for j in js); ss=sum(sp[j][1] for j in js)
    for w,s2 in tm:
        B=[(W+w-i*h)**2+ss+s2 for i in (1,2,3)]
        assert min(x.a for x in B)>0
        left+=6*mult*logratio(B[1],B[0])
        right+=6*mult*logratio(B[2],B[1])
        count+=2*mult
assert count==V
# For eps=10^-5, ln((1+eps)/(1-eps))<3 eps.
err=iv.mpf(['-.00003','.00003'])
rL=left+err; rR=right+err
aL=logratio(1-2*h,1-h); aR=logratio(1-3*h,1-2*h)
base=6/(1-2*h)
lo=base-(rR/V-6*aR)/h
hi=base-(rL/V-6*aL)/h
print("V=",V,"masses=-j/10368, j=1,2,3")
print("free rL",left,"free rR",right)
print("actual rL",rL,"actual rR",rR)
print("actual C lower enclosure",lo,"upper enclosure",hi)
assert lo.a>=iv.mpf('1.4078') and hi.b<=iv.mpf('1.4085')
