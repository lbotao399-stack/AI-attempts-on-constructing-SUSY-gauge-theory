"""Independent exact-fraction scope regressions for the R109 information packet."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import prod

sign = (-1, 1)

def ident(s, t, p):
    return 1-p if s == t else p

def means(atoms, key, scores):
    total, values = defaultdict(F), {}
    for at, mass in atoms:
        k=key(at)
        total[k]+=mass
        if k not in values: values[k]=[F(0)]*len(scores)
        for i,sc in enumerate(scores):
            values[k][i]+=mass*sc(at)
    return {k:tuple(v/t for v in values[k]) for k,t in total.items()}

def allocation():
    # r=(collar, two distinct interior coordinates, two genuine local retained
    # observations and a retained coordinate reading the collar only).
    atoms=[]
    for z,x,y,l,o,k in product(sign,repeat=6):
        p=(F(1,2)*ident(z,x,F(1,5))*ident(z,y,F(2,7))
           *ident(x*z,l,F(1,11))*ident(y*z,o,F(2,9))*ident(z,k,F(3,10)))
        atoms.append(((z,x,y,l,o,k),p))
    assert sum(p for _,p in atoms)==1
    scores=(lambda a:a[1],lambda a:a[2])
    g=means(atoms,lambda a:a[0],scores)
    for sm in range(8):
        key=lambda a: (a[0],)+tuple(a[3+i] for i in range(3) if sm>>i&1)
        h=means(atoms,key,scores)
        A=D=P=U=F(0)
        for a,pr in atoms:
            ox,oy=g[a[0]]
            hx,hy=h[key(a)]
            x,y=a[1:3]
            A+=pr*ox*oy
            D+=pr*(hx-ox)*(hy-oy)
            P+=pr*(x-hx)*(y-hy)
            U+=pr*x*y
        assert D==P==0 and A+D+P==U
    # Predictable random-order policies. Neither stopping nor selecting a label
    # may depend on an unobserved coordinate. The independent seed is disclosed.
    aa=[(a+(u,),pr/2) for a,pr in atoms for u in sign]
    adaptive=0
    for gate in range(16):
        def transcript(a):
            z,x,y,l,o,k,u=a
            first=(u==z)
            values=(l,o)
            i=int(first)
            j=1-i
            # Depend on seed, S, first label and *observed* value only.
            code=(2*(u==1)+(values[i]==1))
            return ((z,u,i,values[i],j,values[j]) if (gate>>code)&1
                    else (z,u,i,values[i],-1))
        h=means(aa,transcript,scores)
        D=P=F(0)
        for a,pr in aa:
            ox,oy=g[a[0]]; hx,hy=h[transcript(a)]; x,y=a[1:3]
            D+=pr*(hx-ox)*(hy-oy)
            P+=pr*(x-hx)*(y-hy)
        assert D==P==0
        adaptive+=1
    assert adaptive==16
    # Countercontrol: only the pooled sum is revealed, not the two coordinates.
    key=lambda a:(a[0],a[3]+a[4])
    h=means(atoms,key,scores)
    D=P=F(0)
    for a,pr in atoms:
        ox,oy=g[a[0]]; hx,hy=h[key(a)]; x,y=a[1:3]
        D+=pr*(hx-ox)*(hy-oy); P+=pr*(x-hx)*(y-hy)
    assert D>0 and P==-D
    return D

def parity(n):
    p=F(1,10*n); s=1-2*p
    atoms=[]
    for x in product(sign,repeat=n):
        for l in product(sign,repeat=n-1):
            prob=F(1,2**n)*prod(ident(a*b,j,p) for a,b,j in zip(x,x[1:],l))
            for r in sign:
                channel=sum(ident(x[0],y,p)*ident(y,r,p) for y in sign)
                atoms.append(((x,l,r),prob*channel))
    g=means(atoms,lambda a:a[1],tuple((lambda a,i=i:a[0][i]) for i in range(n)))
    h=means(atoms,lambda a:a[1:],tuple((lambda a,i=i:a[0][i]) for i in range(n)))
    assert all(all(v==0 for v in gs) for gs in g.values())
    residual=[[F(0)]*n for _ in range(n)]
    for l,r in h:
        for j in range(n):
            assert h[l,r][j]==s**(j+2)*r*prod(l[:j])
    for (_,l,r),w in atoms:
        for i in range(n):
            for j in range(n):
                residual[i][j]+=w*h[l,r][i]*h[l,r][j]
    for i,j in combinations(range(n),2):
        assert residual[i][j]==residual[j][i]==0
    assert sum(residual[i][i] for i in range(n))>=F(2*n,5)
    for i in range(n): assert residual[i][i]==s**(2*i+4)
    return len(atoms),len(h)

d=allocation()
a,b=map(sum,zip(*(parity(n) for n in range(2,6))))
print(f"PASS: 8 coordinate subsets, 16 adaptive protocols, pooled-observation countercontrol D={d}=-P'; "
      f"{a} exact parity atoms, {b} posterior fibers, all annealed cross modes zero.")
