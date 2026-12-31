import sympy as s
from itertools import combinations, product

# Two-square grid as a finite exact coordinate-control, not actual E6 precision.
V=[(x,y) for y in range(2) for x in range(3)]
idx={x:i for i,x in enumerate(V)}
E=[(v,(v[0]+1,v[1])) for v in V if v[0]<2]+[(v,(v[0],v[1]+1)) for v in V if v[1]<1]
eidx={e:i for i,e in enumerate(E)}
n=len(E); nv=len(V)
grad=s.zeros(n,nv-1)
for i,(u,v) in enumerate(E):
    for w,sign in [(u,1),(v,-1)]:
        k=idx[w]
        if k: grad[i,k-1]=sign

curl=s.zeros(2,n)
for x in range(2):
    p=[((x,0),(x+1,0),1),((x+1,0),(x+1,1),1),((x,1),(x+1,1),-1),((x,0),(x,1),-1)]
    for u,v,sg in p: curl[x,eidx[u,v]]=sg
assert curl*grad==s.zeros(2,nv-1)
trees=[I for I in combinations(range(n),nv-1) if grad[list(I),:].det()!=0]
def matrices(F):
    mask=s.diag(*(0 if j in F else 1 for j in range(n)))
    dummy=s.eye(n)-mask
    B=curl*mask
    A=B.T*s.Matrix([[2,1],[1,3]])*B+dummy
    return mask,B,A
def transport(F,H):
    mf,_,_=matrices(F)
    mh,_,_=matrices(H)
    selector=s.zeros(nv-1,n)
    for k,i in enumerate(H):selector[k,i]=1
    j=mh*(s.eye(n)-grad*(selector*grad).inv()*selector)*mf
    for i,h in zip(F,H):j[h,i]=1
    return j

full=[];padded=[]
for F in trees:
    _,B,A=matrices(F)
    full.append(B*A.inv()*B.T)
    # One-coordinate windows deliberately NOT the original E6 windows.
    C=s.diag(*(1/A[i,i] for i in range(n)))
    padded.append(B*C*B.T)
assert all(x==full[0] for x in full)
# A fake principal-window covariance need not be tree-invariant.
assert any(x!=padded[0] for x in padded)
for F,H in product(trees,repeat=2):
    J=transport(F,H)
    _,BF,AF=matrices(F)
    _,BH,AH=matrices(H)
    assert abs(J.det())==1
    assert BH*J==BF
    assert J.T*AH*J==AF
    assert J.inv()*AH.inv()*J.inv().T==AF.inv()

# Every physical four-loop clover orientation, including periodic wraps,
# annihilates additive gradients on 4D torus. Exact integer tangent values.
N=3
def step(x,a,d):return tuple((v+(d if i==a else 0))%N for i,v in enumerate(x))
def pot(x):return sum((i+1)*(v+1)**2 for i,v in enumerate(x))
loops=0
for x in product(range(N),repeat=4):
    for mu,nu in combinations(range(4),2):
        for path in [[(mu,1),(nu,1),(mu,-1),(nu,-1)],
                     [(nu,1),(mu,-1),(nu,-1),(mu,1)],
                     [(mu,-1),(nu,-1),(mu,1),(nu,1)],
                     [(nu,-1),(mu,1),(nu,1),(mu,-1)]]:
            p=x; val=0
            for a,d in path:
                y=step(p,a,d)
                val+=pot(p)-pot(y);p=y
            assert p==x and val==0
            loops+=1
print(f'PASS: {len(trees)**2} exact full forest congruences and contractions, padded negative control, {loops} periodic oriented clover loop gradient controls')
