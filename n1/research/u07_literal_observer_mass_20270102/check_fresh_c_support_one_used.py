"""Exact original fresh based supports, full H transform, one-time flag halo and Used union."""
from itertools import product, permutations, combinations
H=list(product(permutations(range(4)),product((False,True),repeat=4)))
planes=list(combinations(range(4),2))
def add(x,e,n):
    i,s=e;y=list(x);y[i]=(y[i]+s)%n;return tuple(y)
def end(x,path,n):
    for e in path:x=add(x,e,n)
    return x
def pos(p):
    i,j=p;return ((i,1),(j,1),(i,-1),(j,-1))
def rev(path):return tuple((i,-v) for i,v in path[::-1])
def hx(h,x,n):
    p,s=h;y=[0]*4
    for i in range(4):y[p[i]]=x[i]*(1 if s[i] else -1)%n
    return tuple(y)
def hm(h,path):
    p,s=h;return tuple((p[i],v*(1 if s[i] else -1)) for i,v in path)
def hf(h,p):
    P,s=h;i,j=p;k=(0 if s[j] else 3) if s[i] else (1 if s[j] else 2)
    return tuple(sorted((P[i],P[j]))),hm(h,pos(p))[:k]
def reads(o,path,n):
    V={o};E=set()
    for i,s in path:
        y=add(o,(i,s),n);E.add((o if s>0 else y,i));V.add(y);o=y
    return V,E
def based(o,r,p,n):return reads(o,r+pos(p)+rev(r),n)
def support(o,rs,ps,n):
    V={o};E=set()
    for r,p in zip(rs,ps):
        W,F=based(o,r,p,n);V|=W;E|=F
    return V,E
def endpoints(E,n):return {u for x,i in E for u in (x,add(x,(i,1),n))}
def face_reads(o,p,n):return reads(o,pos(p),n)
def incident(x,n):
    return {(end(x,tuple((a,-1) for a,b in zip(p,bits) if b),n),p) for p in planes for bits in product((0,1),repeat=2)}
def flags(X,n):
    F=set().union(*(incident(x,n) for x in X)); E=set().union(*(face_reads(x,p,n)[1] for x,p in F))
    return F,E
def mapedge(h,e,n):
    P,s=h;x,i=e;y=hx(h,x,n)
    if not s[i]:y=add(y,(P[i],-1),n)
    return (y,P[i])
count=0
for n in (1,2,3,7):
    o=tuple((i+1)%n for i in range(4))
    for d in (2,3,4):
        rs=[((0,-1),(1,1),(0,1),(3,-1))*j + ((2,1),)* (n+j) for j in range(d)]
        rs[-1]=()
        ps=[planes[(j+n)%6] for j in range(d)]
        X,E=support(o,rs,ps,n);F,R=flags(X,n)
        assert len(F)<=24*len(X) and len(R)<=96*len(X)
        assert X==({o}|endpoints(E,n))
        for h in H:
            new=[hf(h,p) for p in ps]
            rn=[hm(h,r)+x[1] for r,x in zip(rs,new)];pn=[x[0] for x in new]
            Xh,Eh=support(hx(h,o,n),rn,pn,n)
            assert Xh=={hx(h,x,n) for x in X}
            assert Eh=={mapedge(h,e,n) for e in E}
            _,Rh=flags(Xh,n)
            assert Rh=={mapedge(h,e,n) for e in R}
            count+=1
# Single true nontrivial physical link U_e=-I in otherwise U=I SU2 field:
# for n>2 each incident face using e has chord2 (fundamental chord), else0.
# A one-time halo may itself contain a bad site not in X: iterative closure
# changes the original true good predicate, not just its dependency registry.
n=7;o=(0,0,0,0);X,E=support(o,[(),()],[(0,1),(1,2)],n)
F,R=flags(X,n);Y=endpoints(E|R,n)|X
badedge=None
for x in sorted(Y-X):
    for p in sorted(incident(x,n)-F):
        for e in sorted(face_reads(*p,n)[1]-R):
            # Exactly actual single-link -I chord condition on every positive face.
            if e not in R:
                assert all(e not in face_reads(*f,n)[1] for f in F)
                assert e in face_reads(*p,n)[1] and x in face_reads(*p,n)[0]
                badedge=e;break
        if badedge:break
    if badedge:break
assert badedge is not None
# Original complete active physical coordinates all three colors per raw link;
# add explicit ratio-only Z coordinate outside the raw list, and other role.
raw=E|R;other={(o,3)};Sraw=raw|other
loc=[(e,c) for e in sorted(Sraw) for c in range(3)]+[((badedge),c) for c in range(3)]
Zreads={len(loc)-1};Used={i for i,(e,c) in enumerate(loc) if e in Sraw}|Zreads
assert all(i in Used for i,(e,c) in enumerate(loc) if e in raw)
assert len(loc)-1 in Used and loc[-1][0] not in Sraw
print(f'PASS: {count} exact full H based/flag support transforms; physical one-link SU2 witness against iterative flag expansion; original all-active-colors plus explicit-Z Used union.')
