"""Independent finite exact review of the split fine-distance weight bound. Not a Wilson spectral estimate."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
from itertools import product
from math import floor
here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
for name,sha in [('hodge_split141.md','e2508aa9cb796b5814513d84c1e1ade6c1736f31'),('shell138.md','6bf754a651082b9ff57b44d850b4f1259549b767')]:
    dirs=[here,here.parent/'r141_research',here.parent/'r141_leads/replay_repo'/scope]
    assert any(sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha
               for d in dirs if (p:=d/name).is_file() for b in [p.read_bytes()]),name

def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mm(A,B):return [[dot(r,c) for c in zip(*B)] for r in A]
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def splitJ(n,r,offset):
    # Disjoint exact unit-norm, dense Householder reflectors in local coordinate blocks.
    J=eye(n)
    for block in range(0,n,r+1):
        inds=[(i+offset)%n for i in range(block,min(n,block+r+1))]
        if len(inds)==1:continue
        w=[F(((-1)**i)*(i+2)) for i in range(len(inds))]
        den=dot(w,w)
        for a,i in enumerate(inds):
            for b,j in enumerate(inds):
                J[i][j]-=2*w[a]*w[b]/den
    assert mm(J,J)==eye(n)
    return J
def checkpd(S):
    A=[r[:] for r in S]
    for i in range(len(A)):
        a=A[i][i];assert a>0
        for j in range(i+1,len(A)):
            if A[j][i]:
                f=A[j][i]/a
                for k in range(i+1,len(A)):A[j][k]-=f*A[i][k]
nfix=nnon=0
for n,r in [(8,3),(9,4),(11,3)]:
    Ds=[[min((i-s)%n,(s-i)%n) for i in range(n)] for s in [0,n//3]]
    for D in Ds:
        for rho in [1+F(1,3*r),1+F(1,9*r)]:
            bg,bf=F(5),F(2)
            G=splitJ(n,1,0);J=splitJ(n,r,1)
            nnon+=int(mm(G,J)!=mm(J,G))
            C=[[bg*G[i][j]+bf*J[i][j] for j in range(n)] for i in range(n)]
            # Symmetrization removes every odd tilt. No row-sum surrogate for operator positivity here.
            h=[[C[i][j]*((rho**(D[i]-D[j])+rho**(D[j]-D[i]))/2-1)
                for j in range(n)] for i in range(n)]
            assert h==list(map(list,zip(*h)))
            price=10*(bg+bf*r*r)*(rho-1)**2
            for sign in (-1,1):
                checkpd([[price*F(i==j)+sign*h[i][j] for j in range(n)] for i in range(n)])
                nfix+=1
assert nnon==nfix//2
print(f'2 source pins; {nfix} strict exact rational split-weight operator sandwiches, {nnon} noncommuting split pairs. PASS.')
