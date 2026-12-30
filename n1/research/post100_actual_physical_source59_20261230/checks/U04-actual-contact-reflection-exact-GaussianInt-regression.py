#!/usr/bin/env python3
"""Exact finite matching reflection regression.
Actual #1832 C/gamma spin tables, signed reflected site and diagonal native charge.
Sparse colored slots on 3-point reflected cycle; other axes fixed, not full gauge law.
Python integer pairs are exact Gaussian integers.
"""
import random
Z=(0,0); O=(1,0); N=(-1,0); I=(0,1); MI=(0,-1)
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def mul(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def neg(x):return (-x[0],-x[1])
def conj(x):return (x[0],-x[1])
def total(xs):
    t=Z
    for x in xs:t=add(t,x)
    return t
C=[[Z,N,Z,Z],[O,Z,Z,Z],[Z,Z,Z,O],[Z,Z,N,Z]]
gammas=[
 [[Z,Z,Z,MI],[Z,Z,MI,Z],[Z,I,Z,Z],[I,Z,Z,Z]],
 [[Z,Z,Z,N],[Z,Z,O,Z],[Z,O,Z,Z],[N,Z,Z,Z]],
 [[Z,Z,MI,Z],[Z,Z,Z,I],[I,Z,Z,Z],[Z,MI,Z,Z]],
 [[Z,Z,O,Z],[Z,Z,Z,O],[O,Z,Z,Z],[Z,O,Z,Z]]]
slots=[(x,a,c) for x in range(3) for a in range(4) for c in range(2)]
def J(u,v):
    return neg(C[u[1]][v[1]]) if (u[0],u[2])==(v[0],v[2]) else Z
def contact(f,g):
    return total(mul(mul(x,J(u,v)),y) for u,x in f.items() for v,y in g.items())
def amap(F,G):
    ans=F.copy()
    for k,v in G.items():ans[k]=add(ans.get(k,Z),v)
    return {k:v for k,v in ans.items() if v!=Z}
def scale(c,F):return {k:mul(c,v) for k,v in F.items() if mul(c,v)!=Z}
def product(F,G):
    out={}
    for u,a in F.items():
        for v,b in G.items():out[u+v]=add(out.get(u+v,Z),mul(a,b))
    return {k:v for k,v in out.items() if v!=Z}
def row(f):return {(u,):v for u,v in f.items()}
def centered(fs):
    if not fs:return {():O}
    f,*tail=fs
    ans=product(row(f),centered(tail))
    for j,g in enumerate(tail):
        c=contact(f,g)
        if c!=Z:
            ans=amap(ans,scale(neg(c) if j%2 else c,centered(tail[:j]+tail[j+1:])))
    return ans
def run():
    rng=random.Random(1832)
    num_pairs=num_words=0
    for gamma in gammas:
        Gamma=[[total(mul(C[i][a],gamma[a][j]) for a in range(4)) for j in range(4)]for i in range(4)]
        def T(u):
            x,a,c=u
            return {((-x)%3,b,c):neg(Gamma[a][b]) if x==0 else Gamma[a][b] for b in range(4) if Gamma[a][b]!=Z}
        def reflect(f):
            out={}
            for u,x in f.items():
                for v,t in T(u).items():out[v]=add(out.get(v,Z),mul(conj(x),t))
            return {k:v for k,v in out.items() if v!=Z}
        for u in slots:
            for v in slots:
                assert contact(reflect({v:O}),reflect({u:O}))==conj(J(u,v))
                num_pairs+=1
        def mir(P):
            out={}
            for word,c in P.items():
                W={():conj(c)}
                for u in reversed(word):W=product(W,row(T(u)))
                out=amap(out,W)
            return out
        for k in range(9):
            for _ in range(8):
                fs=[{u:rng.choice([O,N,I,MI,(1,1),(-1,1)]) for u in rng.sample(slots,rng.randint(1,2))}for _ in range(k)]
                assert centered([reflect(f) for f in reversed(fs)])==mir(centered(fs))
                num_words+=1
    print("PASS",num_pairs,"native contact reflection pairs;",num_words,"exact free-word centered matching reflections")
if __name__=='__main__':run()
