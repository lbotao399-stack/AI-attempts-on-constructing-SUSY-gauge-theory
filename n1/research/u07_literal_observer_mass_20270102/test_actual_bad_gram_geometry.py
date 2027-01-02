"""Finite exact geometry diagnostic, not native proof or a Gram calculation."""
from itertools import permutations, product
from fractions import Fraction as F

def site(x,h,n):
    p,s=h
    y=[0]*4
    for i,j in enumerate(p): y[j]=(s[i]*x[i])%n
    return tuple(y)
def stored(e,h,n):
    x,i=e; p,s=h
    y=list(site(x,h,n)); j=p[i]
    if s[i]<0:y[j]=(y[j]-1)%n
    return tuple(y),j
def paper(x,n,cut):
    return tuple((a+b+1)%n for a,b in zip(x,cut))
def unpaper(x,n,cut):
    return tuple((a-b-1)%n for a,b in zip(x,cut))
def signed_paper_stored(e,h,n,cut):
    x,i=e
    old=paper(x,n,cut)
    perm,sign=h
    center=tuple((b+1)%n for b in cut)
    new=list(center)
    for k,j in enumerate(perm):
        new[j]=(center[j]+sign[k]*(old[k]-center[k]))%n
    j=perm[i]
    if sign[i]<0:new[j]=(new[j]-1)%n
    return unpaper(new,n,cut),j
def parent(x,L,m):
    return tuple(((a+(L-1)//2)//L)%m for a in x)
def dist(x,y,n):
    return max(min((a-b)%n,(b-a)%n) for a,b in zip(x,y))

count=0
for L,m in [(3,7),(5,4),(7,5)]:
    n=L*m
    points=[(0,0,0,0),(n-1,n-2,0,1),(L//2,L//2+1,L,0),(L-1,L,L+1,n-1),(2*L-1,L//2,n-1,2)]
    for h in product(permutations(range(4)),product((-1,1),repeat=4)):
        for x in points:
            assert parent(site(x,h,n),L,m)==site(parent(x,L,m),h,m)
            for y in points:
                assert dist(site(parent(x,L,m),h,m),site(parent(y,L,m),h,m),m)==dist(parent(x,L,m),parent(y,L,m),m)
            for i in range(4):
                sx,j=stored((x,i),h,n)
                assert dist(parent(sx,L,m),site(parent(x,L,m),h,m),m)<=1
                for cut in [(0,0,0,0),(1,3,2,4),(n-1,0,L,n-2)]:
                    assert signed_paper_stored((x,i),h,n,cut)==(sx,j)
                    count+=1
# Fixed-stage margin with exact rational B/L (does not prove actual schedule)
margins=0
for L,J in product([3,5,7,11,31,101],range(4,12)):
    P=(J+3)*L; B=5*L+12*P; R=60*B+20
    need=F(B,L)+2+R+3
    r=(need.numerator+8*need.denominator-1)//(8*need.denominator)
    assert need<=8*r
    assert F(10*r)-F(B,L)-2-(R+3)>=2*r
    margins+=1
print(f"PASS {count} cut/signed/centered stored reads; {margins} exact finite-stage radius margins")
