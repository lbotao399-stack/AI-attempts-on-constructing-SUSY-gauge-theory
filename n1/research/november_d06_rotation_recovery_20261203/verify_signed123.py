"""Exact finite endpoint-tree, isotype-boundary, conditional tester and color-Gram checks.
No thermal ensemble is sampled, and no correlation estimate is proved by this script."""
from fractions import Fraction as Q
from itertools import product,permutations
from random import Random
from math import prod
rnd=Random(230123)
dirs=(1,-1,2,-2,3,-3)
def children(w):
    return tuple(w+(i,) for i in dirs if not w or i!=-w[-1])
def reduce_step(w,i):
    return w[:-1] if w and i==-w[-1] else w+(i,)
levels=[[()]]
for k in range(4): levels.append([v for w in levels[-1] for v in children(w)])
words=sum(levels[:3],[]); support=sum(levels[:4],[])
def signed_tree(weights,s):
    kap=s/(1+5*s*s); out={}
    for w,a in weights.items():
        out[w]=out.get(w,0)+a
        for i in dirs:
            v=reduce_step(w,i);out[v]=out.get(v,0)-kap*a
    return out
def formula(f,v,s):
    kap=s/(1+5*s*s)
    a=f(v)-kap*s*sum(f(z) for z in children(v))
    return a-(kap/s*f(v[:-1]) if v else 0)
def tree1(s,rep):
    f={w:Q(rnd.randrange(-4,5),3) for w in words}
    out=signed_tree({w:s**len(w)*a for w,a in f.items()},s)
    assert all(out.get(w,0)==s**len(w)*formula(lambda v:f.get(v,0),w,s) for w in support)
for s in [Q(1,8),Q(1,7),Q(2,15)]:
    for rep in range(6): tree1(s,rep)
# Nonseparable mask on genuine independent word trees. Both B's multiply after the mask.
s=Q(1,8);kap=s/(1+5*s*s); c=(1+5*s*s)/(1-s*s)
small=sum(levels[:2],[])
F={(w,v):rnd.randrange(-2,3) for w in small for v in small}
raw={(w,v):s**(len(w)+len(v))*t for (w,v),t in F.items()}
out={}
for (w,v),t in raw.items():
    for x,p in [(w,1)]+[(reduce_step(w,i),-kap) for i in dirs]:
        for y,q in [(v,1)]+[(reduce_step(v,i),-kap) for i in dirs]:
            out[x,y]=out.get((x,y),0)+p*q*t
for w,v in product(words,repeat=2):
    val=formula(lambda x:formula(lambda y:F.get((x,y),0),v,s),w,s)
    assert out.get((w,v),0)==s**(len(w)+len(v))*val
# Stop-after-prefix cylinder, with and without siblings and an AP-sign choice.
for d in [1,2,5,11]:
    p=(1,2,-1,-2)*d
    f=lambda w:int(w[:len(p)]==p)
    for w in [(),p[:-1],p]+list(children(p[:-1]))+list(children(p))+list(children(p[:-2])):
        val=c*s**len(w)*formula(f,w,s)
        expected=c*kap*s**(len(p)-1)*(1 if w==p else -s if w==p[:-1] else 0)
        assert val==expected
# Independent scalar radial Cayley endpoint representer via shifted Hilbert Gram.
for n in [0,1,2,5,10,24,48]:
    mat=[[Q(1,i+j+3) for j in range(n+1)]+[int(i==0)] for i in range(n+1)]
    for i in range(n+1):
        p=mat[i][i]; assert p
        mat[i]=[v/p for v in mat[i]]
        for k in range(n+1):
            if k==i: continue
            p=mat[k][i]; mat[k]=[a-p*b for a,b in zip(mat[k],mat[i])]
    coeff=[z[-1] for z in mat]
    assert all(sum(t*Q(1,k+j+3) for j,t in enumerate(coeff))==int(k==0) for k in range(n+1))
# Explicit matrices with a noncommuting temporal-bond bridge; independent rational unit axes.
def tr(a): return tuple(zip(*a))
def mm(a,b): return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in tr(b)) for row in a)
def add(a,b,c=1):return tuple(tuple(x+c*y for x,y in zip(i,j)) for i,j in zip(a,b))
def scale(t,m):return tuple(tuple(t*x for x in row) for row in m)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
I=((1,0,0),(0,1,0),(0,0,1))
def axis(t,u):
    h=1+t*t+u*u;return (2*t/h,2*u/h,(1-t*t-u*u)/h)
def rots(n,t):
    x,y,z=n; N=tuple(tuple(a*b for b in n) for a in n)
    A=((0,-z,y),(z,0,-x),(-y,x,0)); co=(1-t*t)/(1+t*t);si=2*t/(1+t*t)
    E=add(scale(co,add(I,N,-1)),scale(si,A))
    return add(N,E),E
for rep in range(130):
    ts=[Q(rnd.randrange(-4,5),rnd.randrange(1,6)) for j in range(9)]
    n=axis(*ts[:2]);m=axis(*ts[2:4]);k=axis(*ts[4:6]);assert dot(n,n)==dot(m,m)==dot(k,k)==1
    P,E=rots(n,ts[6]);Qm,F=rots(m,ts[7]);L,_=rots(k,ts[8])
    EH=mm(mm(tr(E),L),F); R=mm(mm(tr(P),L),Qm)
    Lm=[dot(row,m) for row in L]
    assert sum(x*x for row in EH for x in row)==1+dot(n,Lm)**2
    assert sum(x*x for row in R for x in row)==3
# On a pair of noncommuting banded finite operators with A_i x_i supported at label zero,
# verify the output on an arbitrary joint high mask equals the mixed difference exactly.
for M in [3,6,9]:
    xx=[Q(1,i+1) for i in range(M)];a=[[Q(0) for j in xx] for i in xx]
    for i in range(M):
        for j in [i-1,i+1]:
            if 0<=j<M:a[i][j]=Q(rnd.choice([-3,-2,1,2]),7)
        a[i][i]=(int(i==0)-sum(a[i][j]*xx[j] for j in range(M)))/xx[i]
    f=[[0 if not i*j else rnd.randrange(-3,4) for j in range(M)] for i in range(M)]
    for h,k in product(range(M),repeat=2):
        aa=bb=0
        for i,j in product(range(M),repeat=2):
            t=a[h][i]*a[k][j]*xx[i]*xx[j]
            aa+=t*f[i][j]
            bb+=t*(f[i][j]-f[h][j]-f[i][k]+f[h][k])
        assert aa==bb
print('18 signed one-tree trials; 1369 nonseparable two-tree outputs; four exact prefix cylinders; 7 radial endpoint representers through degree 48; 130 rational contracted SO(3) configurations; 126 mixed isotype-boundary entries. No physical simulation.')
