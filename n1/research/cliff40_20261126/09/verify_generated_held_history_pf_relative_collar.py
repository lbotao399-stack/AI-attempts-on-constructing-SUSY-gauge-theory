"""Exact rational finite-matrix controls for joint history gap and relative collar.
No numerical evidence for gauge posterior locality; the graph and Haar law
are proved from actual source in the note.
"""
import sympy as s
from itertools import product
from fractions import Fraction as F
Q=s.Rational
def joint(D0,qs,scales):
    dims=[D0.rows]+[x.rows for x in qs[:-1]]
    off=[0]
    for n in dims:off.append(off[-1]+n)
    D=s.zeros(off[-1]);D[:dims[0],:dims[0]]=D0
    for i,(q,h) in enumerate(zip(qs,scales)):
        B=s.zeros(q.rows,off[-1]);B[:,off[i]:off[i+1]]=-q
        if i+1<len(dims):B[:,off[i+1]:off[i+2]]=h*s.eye(q.rows)
        D+=B.T*B
    return D,off
def pf(A):
    n=A.rows
    if n==0:return s.Integer(1)
    return sum((-1)**(j+1)*A[0,j]*pf(A.extract([i for i in range(1,n) if i!=j],
                                               [i for i in range(1,n) if i!=j])) for j in range(1,n))
n_gap=n_schur=n_pf=0
for depth in [1,2,3]:
    for choices in product([Q(1,3),Q(2,3)],repeat=depth):
        D0=s.Matrix([[2,Q(1,7)], [Q(1,7),3]])
        qs=[c*s.eye(2) for c in choices]
        D,off=joint(D0,qs,[3]*depth)
        # Schur elimination of actual uncharged scalar-block analogue.
        d=D0;det_prod=s.Integer(1)
        for q in qs:
            M=d+q.T*q;det_prod*=M.det()
            d=9*(s.eye(q.rows)-q*M.inv()*q.T)
        assert D.det()==det_prod
        n_schur+=1
        # Gap bound using rational a=1/3 for L=9, min(m,1)=1.
        for j in range(D.rows+1):
            vals=[(-1)**i*(i+1) for i in range(D.rows)] if j==D.rows else [int(i==j) for i in range(D.rows)]
            v=s.Matrix(vals)
            assert (v.T*D*v)[0]>=Q(4,9)*(v.T*v)[0]
            n_gap+=1
        if depth<=2:
            # Spin J charge doubling: skew matrix Pf sign fixed by Pf(C).
            C=s.kronecker_product(s.eye(D.rows),s.Matrix([[0,1],[-1,0]]))
            A=s.kronecker_product(D,s.Matrix([[0,1],[-1,0]]))
            assert pf(A)==D.det()*pf(C)
            n_pf+=1
# Relative determinant sandwich and resolvent restricted to active index.
n_reset=n_res=0
for n in [3,4,5,6]:
    for a,b,c in product([Q(1,7),Q(2,7)],repeat=3):
        D=3*s.eye(n)
        for i in range(n-1):D[i,i+1]=a;D[i+1,i]=a
        near=s.zeros(n);near[0,0]=b
        remote=s.zeros(n);remote[n-1,n-1]=c
        A=D+near;B=D+near+remote
        U=[0];FAR=[n-1]
        diff=A.inv()-B.inv()
        rhs=A.inv()*remote*B.inv()
        assert diff==rhs
        assert diff.extract(U,U)==A.inv().extract(U,FAR)*remote.extract(FAR,FAR)*B.inv().extract(FAR,U)
        n_res+=1
        # Exact rank-one reset determinant identity gives local relative ratio.
        for E in [s.zeros(n),remote]:
            X=D+E
            ratio=(X+near).det()/X.det()
            assert ratio==1+b*X.inv()[0,0]>0
            n_reset+=1
# Scalar relative normalized law, all actual positive weights, hard zero allowed.
n_norm=0
for lo,hi in [(F(2,3),F(3,2)),(F(1,2),F(5,3))]:
  for g in product([F(0),F(1),F(2)],repeat=3):
    if not any(g):continue
    for base in product([F(1,3),F(2)],repeat=3):
      for r in product([lo,F(1),hi],repeat=3):
        z0=sum(x*y for x,y in zip(g,base)); z=sum(x*y*t for x,y,t in zip(g,base,r))
        assert lo*z0<=z<=hi*z0
        for ga,t in zip(g,r):
            if ga:assert lo/hi <= t*z0/z <= hi/lo
        n_norm+=1
print("PASS gap vectors",n_gap,"Schur determinants",n_schur,"charge Pf",n_pf,
      "rank reset",n_reset,"resolvent",n_res,"positive relative normalized",n_norm)
