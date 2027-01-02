#!/usr/bin/env python3
"""Exact integer flat hard-two Hessian stencil / finite torus trace replay.
Tests the actual coordinate-order 15-link relative tree and four fixed
second crossing links per cell. Does not numerically test the analytic
cluster expansion or the physical fermionic measure.
"""
from itertools import product, combinations
from collections import defaultdict
import numpy as np
from scipy.sparse import coo_matrix

D=4
bits=list(product(range(2),repeat=D))
axes=range(D)
zero=(0,)*D
unit=lambda mu:tuple(int(i==mu) for i in axes)
add=lambda x,y:tuple(a+b for a,b in zip(x,y))
sub=lambda x,y:tuple(a-b for a,b in zip(x,y))
# The coordinate-order root path adds active coordinates in increasing order.
# The final tree edge is obtained by removing the highest active coordinate.
tree=set()
for b in bits:
    if any(b):
        mu=max(i for i in axes if b[i]); tree.add((sub(b,unit(mu)),mu))
fixed_cross={(unit(mu),mu) for mu in axes}
free=[(b,mu) for b in bits for mu in axes if (b,mu) not in tree|fixed_cross]
type_id={q:i for i,q in enumerate(free)}
assert len(tree)==15 and len(fixed_cross)==4 and len(free)==45

def local_edge(fine_x,mu):
    c=tuple(x//2 for x in fine_x); b=tuple(x%2 for x in fine_x)
    key=(b,mu)
    return (c,type_id[key]) if key in type_id else None

def plaquette(x,mu,nu):
    terms=[(x,mu,1),(add(x,unit(mu)),nu,1),(add(x,unit(nu)),mu,-1),(x,nu,-1)]
    return [(e,s) for y,i,s in terms if (e:=local_edge(y,i)) is not None]

# Infinite stencil: root the 96 positively oriented fine plaquettes in cell 0.
H=defaultdict(int)
for b in bits:
    for mu,nu in combinations(axes,2):
        row=plaquette(b,mu,nu)
        for ((a,i),s),((c,j),t) in product(row,repeat=2): H[i,j,sub(c,a)]+=s*t
H={k:v for k,v in H.items() if v}
assert all(H[j,i,tuple(-x for x in a)]==v for (i,j,a),v in H.items())
assert max(max(abs(x) for x in a) for _,_,a in H)<=1

def linear(cell,N):
    q=0
    for x in cell: q=q*N+x
    return q

def periodize(N):
    rows=[]; cols=[]; data=[]
    for a in product(range(N),repeat=D):
        r0=45*linear(a,N)
        for (i,j,d),v in H.items():
            b=tuple((x+y)%N for x,y in zip(a,d))
            rows.append(r0+i); cols.append(45*linear(b,N)+j); data.append(v)
    return coo_matrix((np.asarray(data,dtype=np.int64),(rows,cols)),shape=(45*N**4,)*2).tocsr()

def direct(N):
    # Independent finite-grid incidence on periodic fine plaquettes.
    rows=[]; cols=[]; data=[]; row=0
    for x in product(range(2*N),repeat=D):
        for mu,nu in combinations(axes,2):
            for (cell,i),s in plaquette(x,mu,nu):
                a=tuple(y%N for y in cell)
                rows.append(row); cols.append(45*linear(a,N)+i); data.append(s)
            row+=1
    B=coo_matrix((np.asarray(data,dtype=np.int64),(rows,cols)),shape=(row,45*N**4)).tocsr()
    return B.T@B

def multiply(A,B):
    byrow=defaultdict(list)
    for (j,k,d),v in B.items(): byrow[j].append((k,d,v))
    out=defaultdict(int)
    for (i,j,d),v in A.items():
        for k,e,w in byrow[j]: out[i,k,add(d,e)]+=v*w
    return {key:value for key,value in out.items() if value}

def anchor_trace(A): return sum(v for (i,j,d),v in A.items() if i==j and d==zero)

if __name__=='__main__':
    for N in (1,2,3):
        Dmat=direct(N); Pmat=periodize(N); diff=Dmat-Pmat; diff.eliminate_zeros()
        assert diff.nnz==0, (N,diff.nnz)
        print(f'PASS exact finite incidence versus periodized stencil N={N}, dimension={45*N**4}')
    A=H; tr=[]
    for m in (1,2,3):
        tr.append(anchor_trace(A))
        if m<3: A=multiply(A,H)
    for N in (2,3,4):
        P=periodize(N); A=P
        for m in range(1,min(3,N-1)+1):
            assert int(A.diagonal().sum())==N**4*tr[m-1],(N,m)
            print(f'PASS nonwinding trace N={N}, order={m}, scalar-color anchor={tr[m-1]}')
            if m<min(3,N-1): A=A@P
    # Three color copies give d=135 per cell and triple each anchored trace.
    print('PASS actual free coordinate count 45 per cell, 135 with color; 96 positively counted plaquettes')
