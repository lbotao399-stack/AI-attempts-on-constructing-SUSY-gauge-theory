from fractions import Fraction as F
from itertools import product
u,v=F(3,5),F(4,5)

def add(*ws):
    acc={}
    for w in ws:
        for k,a in w.items(): acc[k]=acc.get(k,0)+a
    return {k:a for k,a in acc.items() if a}
def sc(c,w): return {k:c*a for k,a in w.items() if c*a}
def op(j,dag,w):
    return {(f^(1<<j),h):a*(-1)**((f&((1<<j)-1)).bit_count())
            for (f,h),a in w.items() if bool(f&(1<<j))!=dag}
def bare(i,f,dag,w):
    return add(sc(u,op(i+3*f,dag,w)),sc(v*(-1)**f,op(i+3*(1-f),not dag,w)))
def H(w):
    return add(sc(6,w),*(sc(-1,bare(i,f,True,bare(i,f,False,w)))
            for i,f in product(range(3),range(2))))
def flip(i,w):
    return {(k,i+1 if h==0 else 0):a for (k,h),a in w.items() if h in (0,i+1)}
def A(w):
    return add(*(flip(i,add(bare(i,1,False,w),bare(i,1,True,w))) for i in range(3)))
def dot(v,w):
    return sum(a*w.get(k,0) for k,a in v.items())
def gen(i,j,w):
    bos=add({(f,i+1):a for (f,h),a in w.items() if h==j+1},
            {(f,j+1):-a for (f,h),a in w.items() if h==i+1})
    return add(bos,*(add(op(i+3*c,True,op(j+3*c,False,w)),
                        sc(-1,op(j+3*c,True,op(i+3*c,False,w)))) for c in (0,1)))

p0={(0,0):1}
T={(1<<i,i+1):1 for i in range(3)}
Q={(9<<i,0):1 for i in range(3)}
assert H(p0)==add(sc(6*u*u,p0),sc(-2*u*v,Q))
for i in range(3):
    assert dot(T,A({(9<<i,0):1}))==-u
for i,j in ((0,1),(0,2),(1,2)):
    for w in (p0,T,Q,H(T),A(Q),A(p0)):
        assert gen(i,j,w)=={}
checks=22
for N in (4,6,8,12,20,32,64):
    r=1-F(1,N); z=F(1,4)
    E=lambda k:F(1,2)**(k[0].bit_count()+int(k[1]!=0))
    def Xt(w):
        a=F(dot(T,w),3)
        return add({k:E(k)*b for k,b in w.items()},sc((r-z)*a,T))
    assert Xt(T)==sc(r,T) and Xt(Q)==sc(z,Q)
    # Remove the bound state and prove the opposite orientation compares
    # a pure 3-particle vector to the 1-particle source excitation.
    HTfar=add(H(T),sc(-dot(T,H(T))/3,T))
    assert all(f.bit_count()==3 for f,h in HTfar)
    assert all(f.bit_count()==1 for f,h in A(p0))
    assert dot(HTfar,A(p0))==0
    kap=(1+z)/(2*(1-z))
    Bp0=sc(2*u*v*kap,Q)
    val=-dot(T,A(Bp0))
    assert val==6*u*u*v*kap
    # Unnormalized T gives ||T||²=3, so its coefficient is sqrt(3)
    # times the normalized entry. The positive thermal comparison only
    # uses both original powers of the same soft eigenvalue.
    checks+=6
    for a in range(N+1):
        paired=val*(r**a+r**(N-a))
        assert paired>=2*val*(F(3,4)**4)
        checks+=1
print(f"PASS: {checks} exact local singlet binding, occupation, and two-arc checks")
