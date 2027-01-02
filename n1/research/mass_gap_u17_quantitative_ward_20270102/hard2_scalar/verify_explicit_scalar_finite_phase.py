"""Exact finite-field phase identities, not a bound on physical scalar budget."""
from itertools import permutations, product
from random import Random
from fractions import Fraction as F
R=Random(20270102)
P=97

def rev(w): return [(a,-s) for a,s in w[::-1]]
def walk(x,w,z,n):
    x=list(x); j=0
    for a,s in w:
        if s<0: x[a]-=1
        if a==1: j=(j+s*pow(z,x[0]%n,P))%P
        if s>0: x[a]+=1
    return j

def transform(w,h,sg): return [(h[a],s*sg[a]) for a,s in w]
def record(x,prefix,a,b,h,sg,t):
    w=prefix+[a,b,(a[0],-a[1]),(b[0],-b[1])]+rev(prefix)
    root=[0]*4
    for i in range(4): root[h[i]]=sg[i]*x[i]+t[h[i]]
    pre=transform(prefix,h,sg); aa,bb=transform([a,b],h,sg)
    base=root[:]
    for j,s in pre: base[j]+=s
    for j,s in (aa,bb):
        if s<0: base[j]-=1
    # original swap a.axis>b.axis, native canonical plane b,a
    m=-a[1]*b[1]*sg[a[0]]*sg[b[0]]
    if (h[b[0]],h[a[0]])==(1,0): m=-m
    elif (h[b[0]],h[a[0]])!=(0,1): m=0
    return root,transform(w,h,sg),m,base[0]
checks=0; nonzero=0; pairs=0; winding_nonzero=0
for n in (4,6,8,12,16,24,32):
    z=pow(5,96//n,P); zi=pow(z,-1,P)
    assert pow(z,n,P)==1 and all(pow(z,j,P)!=1 for j in range(1,n))
    for _ in range(1500):
        x=[R.randrange(n) for i in range(4)]; t=[R.randrange(n) for i in range(4)]
        h=R.choice(list(permutations(range(4)))); sg=R.choice(list(product((-1,1), repeat=4)))
        rec=[]
        for k in range(2):
            a,b=sorted(R.sample(range(4),2),reverse=True)
            prefix=[(R.randrange(4),R.choice((-1,1))) for i in range(R.randrange(0,2*n))]
            root,w,m,l=record(x,prefix,(a,R.choice((-1,1))),(b,R.choice((-1,1))),h,sg,t)
            jp,jm=walk(root,w,z,n),walk(root,w,zi,n)
            assert jp==(m*(z-1)*pow(z,l%n,P))%P
            assert jm==(m*(zi-1)*pow(zi,l%n,P))%P
            checks+=2; nonzero+=m!=0; rec.append((jp,jm,m,l))
        jp,jm,m,l=rec[0]; kp,km,v,u=rec[1]
        want=m*v*(z-1)*(zi-1)*(pow(z,(l-u)%n,P)+pow(z,(u-l)%n,P))
        assert (jp*km+jm*kp-want)%P==0
        pairs+=1
        # Actual nonzero winding on a direction-1 periodic circuit.
        sign=R.choice((-1,1)); root=x[:]
        assert walk(root,[(1,sign)]*n,z,n)==sign*n*pow(z,x[0],P)%P
        winding_nonzero+=1
# Signed proper cubic rotations already force Haar rank-two average isotropy.
# This is an algebraic diagnostic, not equality of an untracked Lean projection.
rots=[]
for h in permutations(range(3)):
    parity=(-1)**sum(h[i]>h[j] for i in range(3) for j in range(i+1,3))
    for sg in product((-1,1),repeat=3):
        if parity*sg[0]*sg[1]*sg[2]==1: rots.append((h,sg))
assert len(rots)==24
for _ in range(200):
    m=[[F(R.randrange(-50,51),R.randrange(1,10)) for i in range(3)] for j in range(3)]
    av=[[sum(s[i]*s[j]*m[h[i]][h[j]] for h,s in rots)/24 for j in range(3)] for i in range(3)]
    assert av==[[sum(m[k][k] for k in range(3))/3 if i==j else 0 for j in range(3)] for i in range(3)]
print(f'PASS {checks} signed periodic wave reads ({nonzero} nonzero planes), {pairs} mixed pairs, {winding_nonzero} nonzero winding checks, 200 exact color projections')
