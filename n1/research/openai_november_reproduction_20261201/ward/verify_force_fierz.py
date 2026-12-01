#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product,permutations
import sympy as s
I=s.I
eye=s.eye(2)
zero=s.zeros(2)
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
g=[zero.row_join(-I*q).col_join((I*q).row_join(zero)) for q in sig]+[zero.row_join(eye).col_join(eye.row_join(zero))]
C=g[1]*g[3]
assert C.T==-C
for a in g: assert (C*a).T==C*a
tests=5

def add(*terms):
    out={}
    for d in terms:
        for k,v in d.items():
            out[k]=out.get(k,0)+v
    return {k:v for k,v in out.items() if v}
def mul(*terms):
    out={0:1}
    for d in terms:
        ans={}
        for a,u in out.items():
            for b,v in d.items():
                if a&b:continue
                k=a|b
                q=sum((b&((1<<j)-1)).bit_count() for j in range(a.bit_length()) if (a>>j)&1)
                ans[k]=ans.get(k,0)+(-1)**q*u*v
        out={k:v for k,v in ans.items() if v}
    return out
def sc(c,p):
    return {a:c*v for a,v in p.items() if c*v}

def gen(start):
    return [[{1<<(start+4*c+i):1} for i in range(4)] for c in range(3)]
def mixing(c,x,d,y):
    return [[add(sc(c,x[a][i]),sc(d,y[a][i])) for i in range(4)] for a in range(3)]
def t(n,x,y,p):
    mat=C if n<0 else C*g[n]
    gamma=s.eye(4) if n<0 else g[n]
    ans=[{} for _ in range(4)]
    for a,b,c in permutations(range(3)):
        eps=(-1)**((a>b)+(a>c)+(b>c))
        bil=add(*(sc(eps*mat[i,j],mul(x[b][i],y[c][j])) for i,j in product(range(4),repeat=2) if mat[i,j]))
        for j,l in product(range(4),repeat=2):
            if gamma[j,l]:
                ans[j]=add(ans[j],sc(gamma[j,l],mul(bil,p[a][l])))
    return ans
x,y=gen(0),gen(12)
u=mixing(F(1,2),x,F(1,2),y)
d=mixing(-1,x,1,y)
for w in (x,y,u,d):
    cubic=[t(n,w,w,w) for n in range(4)]
    for j in range(4):
        assert add(*(z[j] for z in cubic))=={}
        tests+=1
for hx,hy in [(1,1),(0,1),(2,-1),(F(5,3),F(7,4))]:
    hp=F(hx+hy,2); hd=hy-hx
    p=mixing(F(hx,2),x,F(hy,2),y)
    for n in range(4):
        left=t(n,x,y,p)
        a,b,c,e,f=t(n,x,x,x),t(n,y,y,y),t(n,d,d,u),t(n,u,d,d),t(n,u,d,u)
        z=t(n,d,d,d)
        for j in range(4):
            assert left[j]==add(sc(F(hx,2),a[j]),sc(F(hy,2),b[j]),
                sc(-hp/2,c[j]),sc(-hp/2,e[j]),sc(-F(hd,2),f[j]),sc(-F(hd,8),z[j]))
            tests+=1
    left=t(-1,x,y,p); b=t(-1,u,d,u); c=t(-1,u,d,d)
    for j in range(4):
        assert left[j]==add(sc(hp,b[j]),sc(F(hd,4),c[j]))
        tests+=1
assert any(t(-1,u,d,u))
tests+=1
print(f"PASS: {tests} exact Grassmann/Fierz and oriented force-pin checks")
