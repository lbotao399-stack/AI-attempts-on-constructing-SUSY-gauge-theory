"""Independent exact rational tests of the four-axis micro-cell average,
graded positional convolution/exponent, and corrected-source covariance.

These synthetic profile coefficients do not assert physical C/Zns laws or
continuum/joint-contact identification. Python Fractions, no floats.
"""
from itertools import product
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict
from math import factorial

zero=(0,0,0,0)
def addvec(x,y):return tuple(a+b for a,b in zip(x,y))
def subvec(x,y):return tuple(a-b for a,b in zip(x,y))
def residue(M,d):return tuple(x%M for x in d)
def coarse(M,q):return tuple(M*x for x in q)
@lru_cache(None)
def cell(M):return tuple(product(range(M),repeat=4))
def lifted(M,r):return addvec(r,coarse(M,tuple((i+1)*(r[(i+1)%4]+1)*(-1)**i for i in range(4))))
def avg(M,F,x,T=lambda d,x:addvec(d,x),R=lambda M,r:r):
    return sum((F(T(R(M,r),x)) for r in cell(M)),Q(0))/M**4

# Exact residue geometry for negative and positive vectors, representative
# independence under coarse periodicity, and all four axes in permutation.
mchecks=0;invariantchecks=0
for M in range(1,6):
    assert len(cell(M))==M**4
    for d in product(range(-3,4),repeat=4):
        r=residue(M,d)
        assert all(0<=x<M for x in r)
        assert all(x%M==0 for x in subvec(d,r))
        assert addvec(r,coarse(M,tuple((x-y)//M for x,y in zip(d,r))))==d
        mchecks+=1
    # F deliberately sensitive to every coordinate's residue and cross terms.
    F=lambda x:Q(1+sum((i+1)*(r+1)**(i+1) for i,r in enumerate(residue(M,x)))
                    +residue(M,x)[0]*residue(M,x)[3])
    v=avg(M,F,zero)
    assert avg(M,lambda _:Q(7,3),zero)==Q(7,3)
    for d in product(range(-2,3),repeat=4):
        assert len({residue(M,addvec(r,d)) for r in cell(M)})==M**4
        assert avg(M,F,d)==v
        assert avg(M,F,d,R=lifted)==v
        invariantchecks+=1
    if M>1:
        F_nonperiodic=lambda x:Q(x[0])
        assert avg(M,F_nonperiodic,zero)!=avg(M,F_nonperiodic,(1,0,0,0))
print("4D residue/Euclidean lift checks",mchecks,"shift and representative-system checks",invariantchecks)

# Ordered physical product-profile model; grade stays with label under common
# translation, coordinates represent distinguishable test profiles.
def letter(grade,l,p):return grade,l,p
def trans(d,w):return tuple((g,l,addvec(p,d)) for g,l,p in w)
def odd(w):return sum(a[0] for a in w)%2
def C(M,w):
    if not w or odd(w):return Q(0)
    # C is even and periodic under COMMON coarse shifts, but nonconstant
    # on microscopic representatives. Include position-relative dependence
    # to expose independent-per-letter averaging bugs.
    p0=w[0][2]
    return Q(1+sum((i+1)*(l+1+sum((mu+1)*r for mu,r in enumerate(residue(M,p))))
                   +sum((mu+1)*b for mu,b in enumerate(subvec(p,p0)))
                   for i,(g,l,p) in enumerate(w))%17)
def Zns(w):
    if not w:return Q(1)
    if odd(w):return Q(0)
    p0=w[0][2]
    return Q(1+sum((i+2)*(l+sum(subvec(p,p0))) for i,(g,l,p) in enumerate(w))%11,3)
@lru_cache(None)
def PC(M,w):return avg(M,lambda t:C(M,t),w,T=trans)
def K(M,w):return Zns(w)-C(M,w) # coboundary identity synthetic K
@lru_cache(None)
def masks(n):return tuple(range(1<<n))
def subset(w,m):return tuple(a for i,a in enumerate(w) if m>>i&1)
def signmask(w,a,b):
    return (-1)**sum(w[i][0]*w[j][0] for i in range(len(w)) for j in range(i)
                     if (a>>i)&1 and (b>>j)&1)
def conv_word(F,G,w):
    full=(1<<len(w))-1
    return sum((signmask(w,a,full^a)*F(subset(w,a))*G(subset(w,full^a)) for a in masks(len(w))),Q(0))

# Literal nilpotent polynomial powers on positional square-zero variables.
def mult(w,P,Qp):
    o=defaultdict(Q)
    for a,c in P.items():
        for b,d in Qp.items():
            if a&b:continue
            o[a|b]+=signmask(w,a,b)*c*d
    return {a:c for a,c in o.items() if c}
def poly(w,F):return {a:c for a in masks(len(w)) if (c:=F(subset(w,a)))}
def exp(w,P):
    assert not P.get(0,0)
    ans=defaultdict(Q,{0:Q(1)});power={0:Q(1)}
    for j in range(1,len(w)+1):
        power=mult(w,power,P)
        for a,c in power.items():ans[a]+=c/factorial(j)
    return {a:c for a,c in ans.items() if c}
def source(M,w,averaged):
    p=poly(w,lambda s: -PC(M,s) if averaged else -C(M,s))
    return mult(w,exp(w,p),poly(w,Zns))
def changed(M,w):
    delta=poly(w,lambda s:C(M,s)-PC(M,s))
    return mult(w,exp(w,delta),source(M,w,False))
def fullcoef(w,p):return p.get((1<<len(w))-1,Q(0))

# Exact transport law for noninvariant arbitrary coefficients, not just
# invariant choices. Distinct profile letters repeated identically allowed.
F=lambda w:Q(1+sum((j+1)*(a[1]+sum(a[2])) for j,a in enumerate(w)))
G=lambda w:Q(3+sum((j+2)*(a[0]+sum(a[2])) for j,a in enumerate(w)),2)
alphabet=(letter(0,0,zero),letter(1,1,(0,1,-1,2)),letter(0,2,(1,2,3,-1)),letter(1,3,(-1,2,0,1)))
checks=0;convchecks=0;cobchecks=0
for M in range(1,5):
    for n in range(4):
        for w in product(alphabet,repeat=n):
            assert source(M,w,True)==changed(M,w)
            assert PC(M,())==0
            if odd(w):assert PC(M,w)==0
            for d in ((-2,0,3,1),(0,0,0,-1),(3,-1,-2,2)):
                y=trans(d,w)
                assert source(M,w,True)==source(M,y,True)
                assert PC(M,y)==PC(M,w)
                assert Zns(y)==Zns(w)
                checks+=1
                assert conv_word(F,G,y)==conv_word(lambda w: F(trans(d,w)),lambda w: G(trans(d,w)),w)
                convchecks+=1
                avK=avg(M,lambda t:K(M,t),w,T=trans)
                assert avK-K(M,w)==C(M,w)-PC(M,w)
                assert K(M,y)-K(M,w)==C(M,w)-C(M,y)
                cobchecks+=1
# Four odd positions explicitly force nontrivial graded signs.
w=(alphabet[1],alphabet[3],alphabet[1],alphabet[3])
assert source(2,w,True)==changed(2,w)

# Wrong average over full *source* rather than exponent. Use one even
# profile repeated twice; C singleton varies by residue, no higher C.
w=(alphabet[0],alphabet[0])
def C1(w):
    return Q(w[0][2][3]%2) if len(w)==1 else Q(0)
# Average C itself yields averaged singleton -1/2 and exp coefficient 1/4;
# average of entire exponent yields mean square 1/2.
oldmean=avg(2,lambda t:fullcoef(t,exp(t,poly(t,lambda s:-C1(s)))),w,T=trans)
new=fullcoef(w,exp(w,poly(w,lambda s:-avg(2,C1,s,T=trans))))
assert (oldmean,new)==(Q(1,2),Q(1,4))
# Fourth direction matters even if all other coordinates trivial.
F4=lambda x:Q(residue(2,x)[3])
assert avg(2,F4,zero)==Q(1,2) and sum((F4((i,j,k,0)) for i,j,k in product(range(2),repeat=3)),Q(0))/8==0
assert sum((Q(1) for _ in cell(2)),Q(0))/2**3!=1
# Wrong sign of the coboundary.
w=(alphabet[0],)
assert C(2,w)-PC(2,w)!=0
assert avg(2,lambda t:K(2,t),w,T=trans)-K(2,w)!=PC(2,w)-C(2,w)
# C periodic and Zns invariant are genuine source requirements.
Fbad=lambda w:Q(w[0][2][0]) if w else Q(1)
w=(alphabet[0],)
assert Fbad(trans((1,0,0,0),w))!=Fbad(w) # even if C=PC=0
# Drop grade preservation (map both odd labels to even). Pullback-convolution
# would claim the false equality with unmodified split signs.
w=(alphabet[1],alphabet[3])
toeven=lambda w:tuple((0,l,p) for g,l,p in w)
f=lambda w:Q(w[0][1]) if len(w)==1 else Q(0)
g=lambda w:Q(1) if len(w)==1 else Q(0)
assert conv_word(f,g,toeven(w))!=conv_word(lambda w:f(toeven(w)),lambda w:g(toeven(w)),w)
# Discard Koszul sign in the transport algebra: direct two-odd word witness.
def no_sign(F,G,w):
    full=(1<<len(w))-1
    return sum((F(subset(w,a))*G(subset(w,full^a)) for a in masks(len(w))),Q(0))
assert no_sign(f,g,w)!=conv_word(f,g,w)
# Averaging a scalar coefficient translates the entire tuple together,
# not independently for each label. Coincident-profile residue indicator.
w=(alphabet[0],alphabet[0])
pairC=lambda w:Q(residue(2,w[0][2])==residue(2,w[1][2]))
assert avg(2,pairC,w,T=trans)==1
assert sum((pairC((trans(d,(w[0],))[0],trans(e,(w[1],))[0]))
            for d in cell(2) for e in cell(2)),Q(0))/2**8==Q(1,16)
# Product-profile evaluation under common displacement agrees with the
# corresponding canonical joint profile pullback pointwise.
def profile_test(label,x):
    return Q(2+label+sum((j+1)*t for j,t in enumerate(x)),3)
def prod_values(xs):
    n=Q(1)
    for z in xs:n*=z
    return n
joint_checks=0
for n in range(5):
    for labels in product((0,1),repeat=n):
        for v in ((-1,2,0,1),(0,0,0,0),(2,-3,1,-1)):
            x=tuple((j%2,j*j%3-1,1-j,j%2) for j in range(n))
            a=prod_values(profile_test(l,subvec(y,v)) for l,y in zip(labels,x))
            # translate each one-position test first, then tensor.
            shifted_tests=tuple((lambda z,l=l: profile_test(l,subvec(z,v))) for l in labels)
            b=prod_values(t(y) for t,y in zip(shifted_tests,x))
            assert a==b
            joint_checks+=1
x=((1,2,0,1),(0,1,3,-1));v=(1,-1,2,0);ls=(0,1)
assert prod_values(profile_test(l,subvec(y,v)) for l,y in zip(ls,x)) != profile_test(ls[0],subvec(x[0],v))*profile_test(ls[1],x[1])
print("actual-exp source/correction/invariance",checks,"noninvariant convolution transport",convchecks,"coboundary",cobchecks,"joint-profile common-shift checks",joint_checks)
print("KILLED nonperiodic C, noninvariant Zns, average-entire-source, omit fourth axis, M^-3 normalization, wrong coboundary sign, parity-changing map, drop Koszul signs, independent per-letter average, translate only one test")
print("PASS exact finite geometry and algebra only")
