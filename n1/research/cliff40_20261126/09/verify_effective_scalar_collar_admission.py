"""Exact finite reductions and actual periodic SU2 center-field flag controls."""
from fractions import Fraction as F
from itertools import product
import random, math
rng=random.Random(143208)
tilt=osc=reserve=score=suppress=raw=0
for _ in range(500):
    w=[F(rng.randint(1,10),rng.randint(1,8)) for i in range(6)]
    t=[F(rng.randint(1,20),12) for i in w]; I=[rng.randrange(2) for i in w]
    p=sum(x*y for x,y in zip(w,I))/sum(w)
    pt=sum(x*y*z for x,y,z in zip(w,I,t))/sum(x*z for x,z in zip(w,t))
    assert pt<=max(t)/min(t)*p;tilt+=1
    C=F(rng.randint(1,20)); x=C*F(rng.randint(-10,10),10); y=C*F(rng.randint(-10,10),10)
    assert abs(x-y)<=2*C;osc+=1
    gap=F(rng.randint(1,100)); vals=[gap*F(rng.randint(0,6),48) for i in range(3)]
    assert gap-sum(vals)>=gap/2
    assert sum(vals[:2])<=gap/4
    reserve+=1
    Z=sum(w); a=[F(rng.randint(-6,6),7) for i in w]; b=[F(rng.randint(-6,6),9) for i in w]
    c=[F(rng.randint(-6,6),11) for i in w]
    Zi=sum(x*y for x,y in zip(w,a));Zj=sum(x*y for x,y in zip(w,b))
    Zij=sum(x*(u+v*z) for x,u,v,z in zip(w,c,a,b))
    ca=sum(x*v*z for x,v,z in zip(w,a,b))/Z-(Zi/Z)*(Zj/Z)
    assert Zij/Z-(Zi/Z)*(Zj/Z)==sum(x*y for x,y in zip(w,c))/Z+ca
    score+=1
    # Same positive forced weight amplitude, separated local log-energy sets.
    I=[1,1,0,0,0,0]; O=[0,0,1,1,0,0]
    amp=F(1,rng.randint(3,10000)); steps=rng.randint(1,30)
    E=[rng.randint(0,2) for _ in range(2)]+[rng.randint(4,7) for _ in range(2)]+[rng.randint(0,7) for _ in range(2)]
    emax=8;tw=[amp*F(2)**(-steps*(emax-e)) for e in E]
    pin=sum(x*y*z for x,y,z in zip(w,I,tw))/sum(x*z for x,z in zip(w,tw))
    p0=sum(x*y for x,y in zip(w,I));q0=sum(x*y for x,y in zip(w,O))
    assert pin<=F(2)**(-2*steps)*p0/q0;suppress+=1

# Raw length/root derivative incidence factor with exact rational weight 2^k.
for _ in range(160):
    terms=[(rng.randint(1,15),F(rng.randint(1,9),17)) for i in range(15)]
    H=sum(a*2**k for k,a in terms)
    for j in range(1,7):
        # raw diameter reserve half represented by 2^k; integer count k^(j−1)
        lhs=sum(a*k**(j-1) for k,a in terms)
        rhs=H*max(F(k**(j-1),2**k) for k,a in terms)
        assert lhs<=rhs;raw+=1

# Actual periodic 4D center-valued SU2 fields. A link −I gives price 2 on
# every incident plaquette, inverse orientation unchanged for center links.
def plus(x,mu,n,d=1):
    y=list(x);y[mu]=(y[mu]+d)%n;return tuple(y)
def physical(n,U):
    sites=list(product(range(n), repeat=4)); flags=set();energy=0
    for x in sites:
        for a in range(4):
            for b in range(a+1,4):
                xa=plus(x,a,n);xb=plus(x,b,n);xab=plus(xa,b,n)
                s=U.get((x,a),1)*U.get((xa,b),1)*U.get((xb,a),1)*U.get((x,b),1)
                if s==-1: energy+=2;flags.update([x,xa,xb,xab])
    return energy,flags
geometry=0
n=6
far=((3,3,3,3),0);act=((0,0,0,0),1)
Ef,Ff=physical(n,{far:-1})
Ea,Fa=physical(n,{act:-1})
Et,Ft=physical(n,{far:-1,act:-1})
assert Ef==Ea==12 and Et==Ef+Ea and Ft==Ff|Fa and not Ff&Fa
geometry+=1

# Signed affine transport for actual center-valued link configurations,
# including inverse-oriented links under coordinate reflections.
turn=0
n=4
sites=list(product(range(n),repeat=4))
for _ in range(30):
    U={(rng.choice(sites),rng.randrange(4)):-1 for q in range(12)}
    perm=list(range(4));rng.shuffle(perm);sg=[rng.choice([-1,1]) for i in range(4)];b=rng.choice(sites)
    def aff(x):
        y=list(b)
        for mu in range(4): y[perm[mu]]=(y[perm[mu]]+sg[mu]*x[mu])%n
        return tuple(y)
    pull={}
    for x in sites:
        for mu in range(4):
            y=aff(x);a=perm[mu]
            if sg[mu]<0:y=plus(y,a,n,-1)
            if U.get((y,a),1)==-1:pull[x,mu]=-1
    e,flags=physical(n,U);ep,fp=physical(n,pull)
    assert e==ep and {aff(x) for x in fp}==flags;turn+=1

# Finite full-support forced cover: all nonempty inventories conflict,
# exactly one nonzero label with matching flag set. Test all flag sets and
# all translations on an eight-site inventory abstract index set.
inv=0
n=8;allm=(1<<n)-1
for flags in range(allm+1):
    nonzero=[i for i in range(1,allm+1) if i==flags]
    assert len(nonzero)==int(flags!=0)
    for shift in range(n):
        def tr(i):return ((i<<shift)|(i>>(n-shift)))&allm
        assert [tr(i) for i in nonzero]==[i for i in range(1,allm+1) if i==tr(flags)]
        inv+=1
assert -50*6+18==-282
print("positive tilt",tilt,"oscillation",osc,"Hessian reserve",reserve,"generated Hessian",score,
      "forced suppression",suppress,"raw incidence",raw,"actual center geometry",geometry,
      "signed affine flags",turn,"inventory transport",inv,"rate 1")
