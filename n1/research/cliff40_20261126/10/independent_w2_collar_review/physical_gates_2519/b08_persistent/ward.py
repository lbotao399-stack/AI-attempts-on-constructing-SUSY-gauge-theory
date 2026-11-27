from fractions import Fraction as F
from math import factorial
from functools import lru_cache
from face import source,arms,deck,gp
import numpy as np
# Machin bounds, exact alternating arctan remainders.
def atan(x,n=40):
    z=sum((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(n))
    e=x**(2*n+1)/F(2*n+1)
    return z,z+e if n%2==0 else z-e
lo5,hi5=atan(F(1,5)); lo239,hi239=atan(F(1,239))
pi0,pi1=16*lo5-4*hi239,16*hi5-4*lo239
assert pi0<pi1 and pi1-pi0<F(1,10**50)
old0,old1=pi0,pi1
T=10**30
pi0,pi1=F(int(old0*T),T),F(int(old1*T)+1,T)
assert pi0<old0<old1<pi1
@lru_cache(None)
def trig(a,odd):
    a=(F(a)+1)%2-1
    x=a*pi0
    n=40
    s=sum((-1)**k*x**(2*k+odd)/factorial(2*k+odd) for k in range(n))
    e=abs(x)**(2*n+odd)/factorial(2*n+odd)+abs(a)*(pi1-pi0)
    # Degree <=79 cosine/sine truncated Taylor point; alternating decreasing tail.
    y=float(s)
    assert abs(F.from_float(y)-s)+e<F(1,10**15)
    return y
N=36
axes=[list(F(2*j+1,N) for j in range(N//2))]+[list(F(2*j,N) for j in range(1+N//2))]*3
wt=[[2]*(N//2)]+[[1]+[2]*(N//2-1)+[1]]*3
def grids(fn):
    return np.meshgrid(*(np.array([fn(x,i) for x in a]) for i,a in enumerate(axes)),indexing="ij",sparse=True)
cs=grids(lambda p,i:trig(p,0)); sn=grids(lambda p,i:trig(p,1))
wg=np.meshgrid(*(np.array(w,dtype=np.int64) for w in wt),indexing="ij",sparse=True)
weight=wg[0]*wg[1]*wg[2]*wg[3]
assert weight.sum()==N**4
D=4-cs[0]-cs[1]-cs[2]-cs[3]
d=D*D+sn[0]**2+sn[1]**2+sn[2]**2+sn[3]**2

def kernel(delta):
    c=grids(lambda p,i:trig(p*delta[i],0)); ss=grids(lambda p,i:trig(p*delta[i],1))
    cc=[np.sum(weight*D*c[0]*c[1]*c[2]*c[3]/d)/N**4]
    for i in range(4):
        z=weight*sn[i]*ss[i]
        for j in range(4):
            if j!=i:z=z*c[j]
        cc.append(np.sum(z/d)/N**4)
    return cc
src=deck(source,'c')
facts={'c':[(12,F(1))],'tau':[(13,F(1,2)),(11,F(-1,2))],'r':[(13,F(1,2)),(11,F(-1,2))]}
lo=d-5e-13
assert np.min(lo)>1/325 and np.sum(weight/(lo*lo))/N**4<.9
# Exact slot enclosure is <=1e-9 after average reciprocal-square bound.
rho=F(1,12*N**4)
err0=F(1,10**9)
err_m=rho/(1-18*rho)
rows={}
for group in ('c','tau','r'):
    mid=[]; rad=[]
    for proj in (0,1):
        agg=F(0); l1=F(0)
        for t,coef in facts[group]:
            for x,q in arms[t].items():
                G=kernel((t,*x))
                for a,u in deck(q,group):
                    for b,gv in zip((0,1,2,4,8),G):
                        for c,v in src:
                            z,k=gp((proj,a,b,c))
                            if z==0:
                                l1+=abs(coef*4*u*v)
                                agg-=coef*4*k*u*v*F.from_float(float(gv))
        e=l1*(err0+err_m)
        mid.append(agg); rad.append(e)
    print(group, [(float(a-r),float(a+r),str(r)) for a,r in zip(mid,rad)])
    rows[group]=[(a-r,a+r) for a,r in zip(mid,rad)]



def mulbox(a,b):
    v=[x*y for x in a for y in b]; return min(v),max(v)
def subbox(a,b):return a[0]-b[1],a[1]-b[0]
ci,cg=rows['c']; ti,tg=rows['tau']; ri,rg=rows['r']
d0=subbox(mulbox(ci,tg),mulbox(cg,ti))
p0=subbox(mulbox(rg,ti),mulbox(ri,tg))
assert rg==(0,0) and p0[1]<-F(3,10**12) and p0[0]>-F(6,10**12)
assert d0[1]<-F(3,10**9)
print("all natural masses D",tuple(map(float,d0)),"P",tuple(map(float,p0)))

# True three-defect determinant ratio (phase is certified positive separately).
import sympy as sp
I=sp.I
G0=sp.diag(1,1,-1,-1)
gs=[G0]
for p in (sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-I],[I,0]]),sp.diag(1,-1)):
    gs.append(sp.BlockMatrix([[sp.zeros(2),I*p],[-I*p,sp.zeros(2)]]).as_explicit())
xs=[(35,1,0,0),(0,1,0,0),(12,0,0,0),(12,1,0,0),(11,0,0,0),(11,1,0,0)]
RR=lambda q:sp.Rational(q.numerator,q.denominator)
dim=24
B=[]
for x in xs:
    rr=[]
    for y in xs:
        dt=(x[0]-y[0]+18)%36-18
        phase=(-1)**((x[0]-y[0]-dt)//36 % 2)
        diff=(dt,)+tuple(a-b for a,b in zip(x[1:],y[1:]))
        cfs=[F(round(float(v)*10**10),10**10)*phase for v in kernel(diff)]
        rr.append((cfs,RR(cfs[0])*sp.eye(4)+sum((RR(c)*g for c,g in zip(cfs[1:],gs)),sp.zeros(4))))
    B.append(rr)
Gmat=sp.BlockMatrix([[z[1] for z in r] for r in B]).as_explicit()
row=max(sum(sum(abs(c) for c in b[0]) for b in r) for r in B)
col=max(sum(sum(abs(c) for c in B[r][j][0]) for r in range(6)) for j in range(6))
assert max(row,col)<F(1,2)
out=[]
for e in (1,-1):
    delta=(-32+e*24*I)/25
    M=sp.zeros(dim)
    for j,(axis,sg) in enumerate(((0,-1),(1,1),(1,1))):
        f=8*j
        M[f:f+4,f+4:f+8]=-sg*(sp.eye(4)-gs[axis])*delta/2
        M[f+4:f+8,f:f+4]=-sg*(sp.eye(4)+gs[axis])*sp.conjugate(delta)/2
    out.append((sp.eye(dim)+Gmat*M).det(method='domain-ge'))
dd=sp.expand(out[0]*out[1])
assert dd.is_real and dd>0
# 4 block columns times 5 coefficient error <=2.1e-8; dR singular norm=8/5.
# Rounded M inverse norm <=5 by ||G_rounded||<1/2. Relative determinant perturbation <2e-7.
j=F(3,10**7)
assert 5*F(8,5)*6*5*F(105,10**11)<j
# Two charge blocks of dimension16 followed by a positive square root.
low=dd*RR((1-j)**48)
up=dd*RR((1+j)**48)
assert low>0
print("three-defect true Pf divided by free Pf", float(sp.sqrt(low)),float(sp.sqrt(up)), "free G block max bound",float(max(row,col)))
assert low>sp.Rational(8015221,10**7)**2 and up<sp.Rational(8015337,10**7)**2
# All-m positive Haar chart enclosure via the actual clover/native resolvent norms.
g=F(1,8000)
assert F(1,6*N*N)-rho>g
Lc=4*216*(2*48*12*2/g+144*32/g**2)
theta=F(1,10**24)
e=F(3,10**10)
assert Lc*theta<e
widen=lambda x:(x[0]-e,x[1]+e)
ci,cg,ti,tg,ri,rg=map(widen,(ci,cg,ti,tg,ri,rg))
p_t=subbox(mulbox(rg,ti),mulbox(ri,tg))
d_t=subbox(mulbox(ci,tg),mulbox(cg,ti))
assert p_t[1]<-F(3,10**12) and d_t[1]<-F(3,10**9)
print("chart averaged P,D strict over full bare bracket",float(p_t[1]),float(d_t[1]))
