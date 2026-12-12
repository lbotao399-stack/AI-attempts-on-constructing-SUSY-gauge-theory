#!/usr/bin/env python3
"""Independent finite parity/oriented-symbol test; exact modular rank certificates."""
from itertools import combinations

P=101
J=10
assert J*J%P==P-1
def inv(x): return pow(x%P,-1,P)
def mult(a,b):
    c=0
    for j in range(2):
        if b>>j&1: c^=a<<j
    return c if c<4 else c^7
def color(v,i):
    T=s=0
    for j in range(4):
        if v>>j&1: T^=j; s^=1
    return T^mult(2^s,i)
def rank(rows):
    Q=[[v%P for v in r] for r in rows]
    r=0
    for j in range(len(Q[0])):
        pivot=next((k for k in range(r,len(Q)) if Q[k][j]),None)
        if pivot is None: continue
        Q[pivot],Q[r]=Q[r],Q[pivot]
        h=inv(Q[r][j]); Q[r]=[h*v%P for v in Q[r]]
        for k in range(len(Q)):
            if k!=r and Q[k][j]:
                f=Q[k][j]
                Q[k]=[(x-f*y)%P for x,y in zip(Q[k],Q[r])]
        r+=1
        if r==len(Q): break
    return r
def curl(z,columns):
    emap={e:j for j,e in enumerate(columns)}
    rows=[]
    for v in range(16):
        for i,j in combinations(range(4),2):
            row=[0]*len(columns)
            for e,d in [((v,i),1),((v^(1<<i),j),z[i]),((v^(1<<j),i),-z[j]),((v,j),-1)]:
                if e in emap: row[emap[e]]+=d
            rows.append(row)
    return rows
def xpose(a):return list(zip(*a))
def matmul(a,b):return [[sum(x*y for x,y in zip(v,w))%P for w in xpose(b)] for v in a]
def schur(z,e1,e2):
    A=curl(z,e1+e2)
    B=curl(tuple(inv(x) for x in z),e1+e2)
    Q=matmul(xpose(B),A)
    assert all(Q[j][k]==6*(j==k) for j in range(16) for k in range(16))
    assert all(Q[j][k]==6*(j==k) for j in range(16,32) for k in range(16,32))
    out=[[Q[i][j]-inv(6)*sum(Q[i][k]*Q[k][j] for k in range(16)) for j in range(16,32)] for i in range(16,32)]
    return [[x%P for x in r] for r in out]
cnt=0
for held in combinations(range(4),2):
    comp=[]
    todo=set(range(16))
    while todo:
        seen={min(todo)}; stack=list(seen); directions=set()
        for v in stack:
            assert sorted(color(v,i) for i in range(4))==list(range(4))
            ns=[i for i in range(4) if color(v,i) in held]
            assert len(ns)==2
            for i in ns:
                w=v^(1<<i)
                assert color(v,i)==color(w,i)
                directions.add(i)
                if w not in seen:
                    seen.add(w); stack.append(w)
        assert len(seen)==8 and directions==set(range(4))
        todo-=seen; comp.append(seen)
    assert len(comp)==2
    active=[[(v,i) for v in range(16) for i in range(4) if color(v,i)==c] for c in range(4) if c not in held]
    for e1,e2 in (active,active[::-1]):
        Q=schur((1,)*4,e1,e2)
        relative=[(1 if v in comp[0] else -1) for v in range(16)]
        u2=[relative[v^(1<<i)]-relative[v] for v,i in e2]
        assert any(u2) and not any(matmul(Q,[[x] for x in u2])[i][0] for i in range(16))
        assert rank(Q)==15
        for i in range(4):
            for e in (J,-J):
                z=[1]*4; z[i]=e
                assert rank(schur(tuple(z),e1,e2))==16
                cnt+=1
assert cnt==96
print("Independent exact R166: all six held pairs, both orders, 12 zero-frequency kernels, 96 nonzero ±i endpoint certificates")
