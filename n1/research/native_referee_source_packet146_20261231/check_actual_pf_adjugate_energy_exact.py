#!/usr/bin/env python3
"""Exact rational physical paired-matrix audit: no numerical tolerances."""
from fractions import Fraction as F
from itertools import product
from random import Random
from functools import lru_cache

def zmat(r,c): return [[F(0) for _ in range(c)] for _ in range(r)]
def eye(n):
    a=zmat(n,n)
    for i in range(n): a[i][i]=F(1)
    return a
def tr(a): return [list(t) for t in zip(*a)]
def mul(a,b):
    return [[sum((x*y for x,y in zip(row,col)),F(0)) for col in tr(b)] for row in a]
def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def sc(s,a): return [[s*x for x in r] for r in a]
def inv(a):
    n=len(a); b=[list(r)+i for r,i in zip(a,eye(n))]
    for i in range(n):
        p=next(k for k in range(i,n) if b[k][i])
        b[i],b[p]=b[p],b[i]; b[i]=[x/b[i][i] for x in b[i]]
        for k in range(n):
            if k!=i and b[k][i]:
                c=b[k][i]; b[k]=[x-c*y for x,y in zip(b[k],b[i])]
    return [r[n:] for r in b]
def skew(a): return add(a,tr(a))==zmat(len(a),len(a))
def pf(a):
    assert skew(a)
    @lru_cache(None)
    def rec(ids):
        if not ids: return F(1)
        return sum(((-1)**j*a[ids[0]][ids[j]]*rec(ids[1:j]+ids[j+1:]) for j in range(1,len(ids))),F(0)) * -1
    return rec(tuple(range(len(a))))
def paired_lift(a):
    b=zmat(2*len(a),2*len(a[0]))
    for i,r in enumerate(a):
        for j,x in enumerate(r):
            for t in (0,1): b[2*i+t][2*j+t]=x
    return b
def charge(signs):
    c=zmat(2*len(signs),2*len(signs))
    for i,s in enumerate(signs):
        c[2*i][2*i+1]=F(s); c[2*i+1][2*i]=-F(s)
    return c
def gram(a): return mul(tr(a),a)
def submatrix(a,ids): return [[a[i][j] for j in ids] for i in ids]

def main():
    rng=Random(142337)
    tests=0
    for np,nm,op,om in [(2,2,1,1),(3,2,2,2),(3,3,1,3),(4,3,2,2),(4,4,3,1),(3,4,3,1)]:
      for run in range(3):
        n=np+nm; m=F(1+run,5+run); lam=1-m
        t0=zmat(n,n)
        for i,j in product(range(np),range(nm)):
            v=F(rng.randint(-4,4),rng.randint(1,5))
            t0[i][np+j]=v; t0[np+j][i]=-v
        t=paired_lift(t0)
        c=charge([1]*np+[-1]*nm)
        assert mul(tr(t),c)==mul(c,t)
        k=inv(add(sc(m,eye(2*n)),t))
        assert sc(F(1,2),add(k,tr(k)))==sc(m,gram(k))
        b0=zmat(op+om,n)
        # unit triangular pivot submatrix forces full row rank without orthogonality.
        for i in range(op):
            b0[i][i]=F(1+i)
            for j in range(i+1,np): b0[i][j]=F(rng.randint(-3,3),4)
        for i in range(om):
            b0[op+i][np+i]=F(2+i)
            for j in range(i+1,nm): b0[op+i][np+j]=F(rng.randint(-3,3),5)
        b=paired_lift(b0); ci=charge([1]*op+[-1]*om)
        for scale in (F(1),lam):
          kk=sc(scale,k); a=mul(mul(b,kk),tr(b)); ai=inv(a)
          assert mul(tr(a),ci)==mul(ci,a)
          h=mul(a,inv(ci)); p=abs(pf(h)); assert p>0
          v=mul(mul(kk,tr(b)),ai)
          assert sc(m/scale,gram(v))==sc(F(1,2),add(ai,tr(ai)))
          for j in range(len(a)):
              partner=j^1
              ids=[i for i in range(len(a)) if i not in (j,partner)]
              assert p*ai[j][j]==abs(pf(submatrix(h,ids)))
          # Rank-deficient repeated pair old row makes full external Pf identically zero.
          rep=b+b[:2]
          for fidx,gidx in [(0,1),(2*n-2,2*n-1)]:
              rows=rep+[eye(2*n)[fidx],eye(2*n)[gidx]]
              # use original charge on fine rows, not a manufactured covariance
              ext=mul(mul(rows,mul(kk,inv(c))),tr(rows))
              assert pf(ext)==0
          tests+=1
    print(f"PASS {tests}: exact paired rectangular adjugate energy, same-partner Pf cofactor and rank-deficient full external collision")
if __name__=='__main__': main()
