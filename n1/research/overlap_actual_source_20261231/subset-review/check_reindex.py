"""Exact finite pointwise reflection/reindex checks (not a Schwartz/physics test)."""
from itertools import product

Z=(0,0); ONE=(1,0); M=(-1,0); I=(0,1); MI=(0,-1)
def mul(a,b):return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def star(a):return a[0],-a[1]
def total(seq):
    a=Z
    for x in seq:a=add(a,x)
    return a
def times(seq):
    a=ONE
    for x in seq:a=mul(a,x)
    return a
C=[[Z,ONE,Z,Z],[M,Z,Z,Z],[Z,Z,Z,M],[Z,Z,ONE,Z]]
G=[[[Z,Z,Z,MI],[Z,Z,MI,Z],[Z,I,Z,Z],[I,Z,Z,Z]],
   [[Z,Z,Z,M],[Z,Z,ONE,Z],[Z,ONE,Z,Z],[M,Z,Z,Z]],
   [[Z,Z,MI,Z],[Z,Z,Z,I],[I,Z,Z,Z],[Z,MI,Z,Z]],
   [[Z,Z,ONE,Z],[Z,Z,Z,ONE],[ONE,Z,Z,Z],[Z,ONE,Z,Z]]]
S=[[[total(mul(C[i][k],g[k][j]) for k in range(4)) for j in range(4)] for i in range(4)] for g in G]
LABELS=[(0,u) for u in (0,1)]+[(1,r,s,a) for r,s,a in product(range(4),repeat=3)]
def coeff(axis,l,m):
    if l[0]!=m[0]:return Z
    if l[0]==0:return ONE if l[1]!=m[1] else Z
    if l[1:3]!=m[1:3]:return Z
    sg=M if (l[1]==axis)^(l[2]==axis) else ONE
    return mul(sg,S[axis][l[3]][m[3]])
def image(axis,l):
    if l[0]==0:return 0,1-l[1]
    a=l[3]
    b=(2,3,0,1)[a] if axis<2 else 3-a
    return l[0],l[1],l[2],b
def reflpoint(axis,u,x):return tuple(2*u-t if i==axis else t for i,t in enumerate(x))
# Pointwise complex-valued profiles distinct in coordinate and label order.
# Evaluation at these points is enough to test dependent reindexing algebra.
def f(test,x):
    return (2+test+sum((i+1)*t for i,t in enumerate(x)),
            test-3+sum((5-i)*t for i,t in enumerate(x)))
def weight(labels):
    return (1+sum((j+2)*(3+sum(l)) for j,l in enumerate(labels))%17,
            2+sum((j+1)*sum(l) for j,l in enumerate(labels))%11)
def hierarchy(labels,testvalue): return mul(weight(labels), testvalue)
def canonical_profile(axis,u,w,v,x):
    m=len(w)
    left=times(f(t,reflpoint(axis,u,x[m-1-i])) for i,(_,t) in enumerate(w))
    right=times(f(t,x[m+j]) for j,(_,t) in enumerate(v))
    return mul(star(left),right)
def direct_source(axis,u,w,v,x):
    k=len(w); rw=w[::-1]
    p=canonical_profile(axis,u,w,v,x)
    bs=tuple(l for l,t in v)
    def term(ms):
        c=times(coeff(axis,l,m) for (l,t),m in zip(rw,ms))
        return Z if c==Z else mul(c,hierarchy(ms+bs,p))
    # Exhaust all reflected labels through k=2. Higher k uses individually
    # independently verified exact support of each coefficient row.
    if k<=2:return total(term(ms) for ms in product(LABELS,repeat=k))
    nz=[tuple(m for m in LABELS if coeff(axis,l,m)!=Z) for l,t in rw]
    return total(term(ms) for ms in product(*nz))
def word_side(axis,u,w,v,x,mode='good'):
    k=len(w); rw=w if mode=='noreverse' else w[::-1]
    ls=tuple(image(axis,l) for l,t in rw)+tuple(l for l,t in v)
    vals=[]
    for i,(l,t) in enumerate(rw):
        z=x[i]
        if mode=='misorder_coordinates':z=x[k-1-i]
        if mode!='noreflect':z=reflpoint(axis,u,z)
        q=f(t,z)
        if mode!='noconj':q=star(q)
        p=coeff(axis,l,image(axis,l))
        if mode=='nophase':p=ONE
        elif mode=='conjphase':p=star(p)
        vals.append(mul(p,q))
    for j,(l,t) in enumerate(v):
        vals.append(f(t,x[k+j]))
    return hierarchy(ls,times(vals))

row_checks=0
for axis,l,m in product(range(4),LABELS,LABELS):
    assert coeff(axis,l,m)==(coeff(axis,l,image(axis,l)) if m==image(axis,l) else Z)
    row_checks+=1
sample=((0,0),(0,1),(1,0,1,0),(1,2,3,1),(1,1,0,2))
mutants={}
count=0
for axis in range(4):
    for k in range(4):
        for l in range(3):
            if k+l>4:continue
            # Exhaust label pairs for bounded words; use the same test indices
            # for some repeated labels and distinct ones for others.
            for inds in product(range(len(sample)),repeat=k+l):
                w=tuple((sample[h],(i+h)%4) for i,h in enumerate(inds[:k]))
                v=tuple((sample[h],(i+2*h)%4) for i,h in enumerate(inds[k:]))
                x=tuple((i%2-1,2-i,(i+2)%3-1,i*i%5-2) for i in range(k+l))
                if count%7==0 and x:x=(x[0],)*len(x) # repeated coordinates
                a=direct_source(axis,2,w,v,x)
                b=word_side(axis,2,w,v,x)
                assert a==b,(axis,w,v,x,a,b)
                for mode in ('noreverse','misorder_coordinates','noreflect','noconj','nophase','conjphase'):
                    if mode not in mutants and word_side(axis,2,w,v,x,mode)!=a:
                        mutants[mode]=(axis,w,v)
                count+=1
assert len(mutants)==6
print("actual 66x66 row checks",row_checks,"dependent profile/coefficient equality",count)
print("killed mutations:",', '.join(mutants))
print("PASS (finite pointwise algebra only)")
