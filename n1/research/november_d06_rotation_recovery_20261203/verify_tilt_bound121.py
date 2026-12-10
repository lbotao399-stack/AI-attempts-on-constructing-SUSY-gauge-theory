"""Independent exact finite tests only; no toy thermal state replaces Wilson X."""
from fractions import Fraction as F
from itertools import product
from collections import Counter

def add(v,w,k=1):
    out=dict(v)
    for j,x in w.items():
        out[j]=out.get(j,0)+k*x
    return {j:x for j,x in out.items() if x}
def char(j,v):
    # j,k twice the actual spins. Haar-orthonormal SU(2) class functions
    # on the holonomy of a genuine four-distinct-link plaquette.
    out=Counter()
    for k,x in v.items():
        for l in range(abs(j-k),j+k+1,2):
            out[l]+=x
    return {j:x for j,x in out.items() if x}
def xi(h,v):
    return add(char(2*h,v),char(2*h-2,v),-1)
def proj(v,cond):
    return {j:x for j,x in v.items() if cond(j)}
def dot(v,w):
    return sum(x*w.get(j,0) for j,x in v.items())
def qmul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(x):
    a,b,c,d=x
    return a,-b,-c,-d
def ch(j,s): # χ_(j/2) = U_j(s)
    a,b=F(1),2*s
    for _ in range(j): a,b=b,2*s*b-a
    return a
def qpow(q,n):
    p=(1,0,0,0)
    for _ in range(n): p=qmul(p,q)
    return p
def quaternion_cases():
    A=tuple(tuple(map(F,v)) for v in
            ((F(3,5),F(4,5),0,0),(F(5,13),0,F(12,13),0),(F(7,25),0,0,F(24,25))))
    n=0
    for a,b,c,d in product(A,repeat=4):
        g=qmul(qmul(a,b),qmul(inv(c),inv(d)))
        assert sum(x*x for x in g)==1
        for h in range(1,9):
            adj=ch(2,qpow(g,h)[0]); x=ch(2*h,g[0])-ch(2*h-2,g[0])
            assert adj==1+x and x*x==2+ch(4*h,g[0])-ch(4*h-2,g[0])
            n+=1
    return n

def coherent_cases():
    pairs=coh=0
    for h in range(6,23):
        for l in range(1,min(7,h-1)):
            # Work on genuine invariant plaquette class subspace; the four
            # link spins j/2 match. Full non-class sectors are proved by PW.
            lo=lambda j: j<=l
            high=lambda j: 2*h-2-l<=j<=2*h+l
            for i in range(l+1):
                for k in range(l+1):
                    x,y=xi(h,{i:1}),xi(h,{k:1})
                    assert x==proj(x,high)
                    assert dot(x,y)==2*(i==k)
                    pairs+=1
            # Coherent mixtures do not commute with the spin projections or Y.
            vectors=[{j:F((-1)**(j+seed)*(j+1+seed),j+2) for j in range(l+1)}
                     for seed in range(3)]
            for k,v in enumerate(vectors):
                v[2*h+k]=F(k+1,9)
                v[4*h]=F(-1,11)
            # Tr(rho A*A) = sum_column ||A v||². Actual X not simulated here.
            assert sum(v[0]*v[4*h] for v in vectors)!=0
            zv=ze=zr=0
            for v in vectors:
                y={j:x/F(j+2) for j,x in v.items()}; e=proj(y,lo); rem=add(y,e,-1)
                full=proj(add(y,xi(h,y)),high); low=xi(h,e)
                delta=add(full,low,-1)
                assert dot(low,low)==2*dot(e,e)
                assert dot(delta,delta)<=9*dot(rem,rem)
                zv+=dot(full,full); ze+=dot(e,e); zr+=dot(rem,rem)
            # sqrt(zv)+3sqrt(zr)>=sqrt(2ze); eliminate square roots exactly
            u=2*ze-zv-9*zr
            assert u<=0 or u*u<=36*zv*zr
            coh+=1
    return pairs,coh

def numerical():
    q=F(88,100); s=F(94,100); r=F(1,1000); d=1-s*s
    assert 13**2*(1-q*q)**3 < (3-2*q*q)**2
    # Direct positive partial cosh series cross-check from R120 even moments.
    # (3-2x)(1-x)^(-3/2); binomial coefficients followed by subtraction.
    a=F(1); old=0; series=0
    for k in range(26):
        series+=(3*a-2*old)*q**(2*k)
        old=a; a=a*F(2*k+3,2*k+2)
    assert series>13
    assert d>F(34,100)**2
    bound=2*(3-2*s*s)/(d*F(34,100))+s/d
    assert bound<200 and 2*200/(s-q)**2<120000
    p=2*r
    assert (13*p*p/6-120000*p**4/120-p*p/4)/r**2>F(76,10)>F(67,10)
    assert (F(27,100)*4+F(39,10))*r<F(6,10)
    return series

if __name__=='__main__':
    a=quaternion_cases(); b,c=coherent_cases(); numerical()
    print(f'PASS: {a} exact non-Abelian four-link/power character checks; '
          f'{b} low-column high-box Gram entries; {c} correlated non-spin-diagonal '
          'density fixtures; exact independent q-moment/retained/price margins.')
