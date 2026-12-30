#!/usr/bin/env python3
"""Exact finite algebra checks for separated index-four saturation.

The tests check quaternionic Majorana compression signs/mixed Pf coefficients,
refinement support incidence and rational constants. They do not test the
analytic index theorem, unique continuation, compactness, or gauge integrals.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

Z=(0,0); U=(1,0); I=(0,1)
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[0],-x[1])
def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def cj(x): return (x[0],-x[1])
def sm(xs):
    r=Z
    for x in xs:r=add(r,x)
    return r
def mm(A,B):return [[sm(mul(x,y) for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def adj(A):return [[cj(x) for x in row] for row in zip(*A)]
def ma(A,B):return [[add(x,y) for x,y in zip(a,b)] for a,b in zip(A,B)]
def pf4(A):
    for i in range(4):
        for j in range(4):assert A[i][j]==neg(A[j][i])
    return sm([mul(A[0][1],A[2][3]),neg(mul(A[0][2],A[1][3])),mul(A[0][3],A[1][2])])
def qmat(q):
    z,w=q[:2],q[2:]
    return [[z,w],[neg(cj(w)),cj(z)]]
def qherm(a,d,q):
    b=qmat(q); c=adj(b)
    return [[(a,0),Z,*b[0]],[Z,(a,0),*b[1]],[*c[0],(d,0),Z],[*c[1],Z,(d,0)]]
def qfull(Q):
    p,q,r,s=map(qmat,Q)
    return [p[0]+q[0],p[1]+q[1],r[0]+s[0],r[1]+s[1]]
def trace2(A):
    z=sm(A[i][i] for i in range(4));assert z[1]==0 and z[0]%2==0;return z[0]//2

def algebra():
    rng=Random(2612264);n=0
    for eps in (+1,-1):
        C=[[Z,(-eps,0),Z,Z],[(eps,0),Z,Z,Z],[Z,Z,Z,(-eps,0)],[Z,Z,(eps,0),Z]]
        assert C[0][1]==(-eps,0) and pf4(C)==U;n+=2
        # Direct arbitrary Hermitian coefficient, including indefinite cases.
        for _ in range(256):
            a,d,b,c=(rng.randint(-7,7) for i in range(4))
            q=tuple(rng.randint(-5,5) for i in range(4));r=tuple(rng.randint(-5,5) for i in range(4))
            A=qherm(a,d,q);B=qherm(b,c,r)
            pA=pf4(mm(C,A));pB=pf4(mm(C,B));pAB=pf4(mm(C,ma(A,B)))
            expectedA=a*d-sum(x*x for x in q)
            expected=a*c+d*b-2*sum(x*y for x,y in zip(q,r))
            assert pA==(expectedA,0);n+=1
            assert sm([pAB,neg(pA),neg(pB)])==(expected,0);n+=1
            assert expected==trace2(A)*trace2(B)-trace2(mm(A,B));n+=1
        # Build nonnegative A=R^*R, B=S^*S, no inversion or eigensolver.
        for _ in range(256):
            arr=lambda: qfull([tuple(rng.randint(-3,3) for i in range(4)) for k in range(4)])
            R,S=arr(),arr();A,B=mm(adj(R),R),mm(adj(S),S)
            pA=pf4(mm(C,A));pB=pf4(mm(C,B));mix=sm([pf4(mm(C,ma(A,B))),neg(pA),neg(pB)])
            assert pA[1]==pB[1]==mix[1]==0 and pA[0]>=0 and pB[0]>=0 and mix[0]>=0;n+=1
            if pA[0]>0 and pB[0]>0:
                assert mix[0]>0;n+=1
    # Explicit separated rank-one complementary and coincident rank-one null.
    C=[[Z,(-1,0),Z,Z],[U,Z,Z,Z],[Z,Z,Z,(-1,0)],[Z,Z,U,Z]]
    A=qherm(1,0,(0,0,0,0));B=qherm(0,1,(0,0,0,0))
    assert pf4(mm(C,A))==pf4(mm(C,B))==Z and pf4(mm(C,ma(A,B)))==U;n+=1
    assert pf4(mm(C,ma(A,A)))==Z;n+=1
    return n

def incidence():
    n=0;max_seen=0
    for N in (3,4,5):
      for axis in range(4):
        shape=[N]*4;shape[axis]*=3;counts={}
        for x in product(*(range(k) for k in shape)):
          y=list(x);y[axis]//=3;y=tuple(y)
          def step(z,i):return tuple((v+(j==i))%N for j,v in enumerate(z))
          for mu,nu in combinations(range(4),2):
            p=(y,mu,nu);parents={p}
            if axis not in (mu,nu):
              for z,d in ((y,mu),(step(y,nu),mu),(y,nu),(step(y,mu),nu)):
                parents.add((z,*sorted((axis,d))))
            assert 1<=len(parents)<=5;n+=1
            for p in parents:counts[p]=counts.get(p,0)+1
        a=max(counts.values());max_seen=max(max_seen,a);assert a<=1458;n+=1
    # Coarse bounds independent of pi transcendence.
    pi_upper=F(22,7);CB=5184*60*pi_upper*pi_upper
    assert CB*F(1,60*4**12)<F(1,100);n+=1
    assert F(1,60)*F(5,4)<=F(1,48);n+=1
    assert (1+4*F(1001,1000))**2<36;n+=1
    assert 3**4*3*6==1458<2000;n+=1
    print('max exact tested old-face incidence',max_seen,'(uniform proof bound 2000)')
    return n
if __name__=='__main__':
    a,b=algebra(),incidence();print('PASS',a,'Gaussian-integer Pfaffian/trace/positivity checks;',b,'incidence/rational checks; total',a+b)
