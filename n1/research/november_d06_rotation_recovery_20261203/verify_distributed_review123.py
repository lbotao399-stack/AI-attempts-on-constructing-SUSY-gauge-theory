"""Independent finite Haar-duality fixture + analytic-rate arithmetic, no Wilson simulation."""
from itertools import permutations,product
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
p=Path(__file__).with_name("distributed123.md");s=p.read_bytes()
assert sha1(b"blob "+str(len(s)).encode()+b"\0"+s).hexdigest()=="3a193010e4d68c13ab0bdc1f85cd63634694c4d5"
# Discrete Haar test on S3; independent of author's rational quaternion point tests.
# 3-cycle step, cycle length m=4 => h^4=h, a noncentral endpoint rotation.
G=list(permutations(range(3)));e=(0,1,2); H=[(1,2,0),(2,0,1)]
def mult(x,y):return tuple(x[i] for i in y)
def inv(x):return tuple(x.index(i) for i in range(3))
def pref(g):
    v=e;out=[v]
    for x in g:
        v=mult(v,x);out.append(v)
    return out
def step(g,h):
    p=pref(g)
    return tuple(mult(mult(mult(inv(v),h),v),x) for v,x in zip(p,g))
def chi(g):return sum(i==j for i,j in enumerate(g))-1
def w(g,k):
    a,b,c,d=g
    return (1+G.index(mult(a,c)))**(k%3+1)*(1+G.index(mult(b,d))) + (3+G.index(pref(g)[-1]))**2+3*int(a==d)+5*int(b==c)
tot=0
for k in range(6):
    base=left=right=0
    for g in product(G,repeat=4):
        f=chi(pref(g)[-1]);W=w(g,k);base+=f*W
        for h in H:
            pg=step(g,h);assert step(pg,inv(h))==g
            assert pref(pg)[-1]==mult(h,pref(g)[-1])
            left+=chi(pref(pg)[-1])*W
            right+=f*w(step(g,inv(h)),k)
            tot+=1
    # class-average acts by -1/2 on standard characters, cancel normalization.
    assert left==right==-base and base!=0
# self-face plus five singleton-face costs for each of four corner edges.
# Exact identity quantifies optimal uniform split for this unsigned one-loop form.
n=0
for a,b,c,d in product(range(7),repeat=4):
    u=[F(t,9) for t in (a,b,c,d)];z=sum(u);ss=sum(v*v for v in u)
    pair=sum((x-y)**2 for i,x in enumerate(u) for y in u[i+1:])
    assert z*z+5*ss==F(9,4)*z*z+F(5,4)*pair
    n+=1
# Independent log bound via dyadic range reduction: log(4+sqrt(11)) =
# 3 log 2 - 2 atanh((8-(4+sqrt(11)))/(8+(4+sqrt(11)))).
def atanh_bounds(x,k):
    v=sum(x**(2*i+1)/(2*i+1) for i in range(k))
    return v,v+x**(2*k+1)/((2*k+1)*(1-x*x))
slo=F(33166247903,10**10);shi=slo+F(1,10**10);assert slo*slo<11<shi*shi
L,Hh=atanh_bounds(F(1,3),16)
def rho(s):return (4-s)/(12+s)
R=rho(slo);r=rho(shi)
lo=6*L-2*atanh_bounds(R,7)[1];hi=6*Hh-2*atanh_bounds(r,7)[0]
v=F(47,2000)
assert F(3750246,10**7)<8*v*lo+2*v*v/F(126,100)<8*v*hi+2*v*v/F(126,100)<F(3750247,10**7)
assert F(3745149,10**7)<8*v*lo+2*v*v/F(301,100)<8*v*hi+2*v*v/F(301,100)<F(3745150,10**7)
assert F(501,1000)*F(9,4)<F(113,100)
assert F(501,1000)*F(5,2)<F(126,100)
print(f"PASS: {tot} S3 full-Haar term pairs, 6 nonzero bilinear transpose sums with genuine central eigenvalue -1/2; {n} exact uniform-split optimality identities; two independently certified narrow amplitude intervals.")
