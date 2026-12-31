"""Exact algebra/numerical gate fixtures; not a numerical physical RG run."""
from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(44299)

def tr(A):return [list(x) for x in zip(*A)]
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in tr(B)] for a in A]
def inv(A):
    n=len(A);v=[list(a)+[F(i==j) for j in range(n)] for i,a in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n) if v[k][i]);v[i],v[k]=v[k],v[i]
        p=v[i][i];v[i]=[x/p for x in v[i]]
        for j in range(n):
            if j!=i:
                p=v[j][i];v[j]=[x-p*y for x,y in zip(v[j],v[i])]
    return [a[n:] for a in v]
def absmax(Ms):
    return [[max(abs(A[i][j]) for A in Ms) for j in range(len(Ms[0][0]))] for i in range(len(Ms[0]))]
def rw(A):return max(map(sum,A))
def rc(A):return max(rw(A),rw(tr(A)))
def sub(A,T,J):return [[A[i][j] for j in J] for i in T]

# Three positive real covariance matrices, every selected read set, and
# actual zero-extended principal inverse for each. Sup before sum, not
# sup of a base-specific row.
projections=0; row_controls=0; shifts=0
for n in [3,4,5,6]:
    Cs=[];Is=[];Ds=[];Rs=[];Bs=[]
    for k in range(3):
        A=[[F(0)]*n for _ in range(n)]
        for i in range(n):
            A[i][i]=F(3+rng.randint(0,4))
            for j in range(i+1,n):A[i][j]=A[j][i]=F(rng.randint(-2,2),5*n)
        assert all(A[i][i]>sum(abs(A[i][j]) for j in range(n) if i!=j) for i in range(n))
        Cs.append(A)
        # coefficientwise polynomial vector with signed terms; columns index
        # an exact fixed finite source coefficient roster.
        b=[[F(rng.randint(-2,2),5) for j in range(2*n)] for i in range(n)]
        Bs.append(b)
        for mask in range(1<<n):
            T=[i for i in range(n) if mask>>i&1]
            J=[[F(0)]*n for _ in range(n)]
            if T:
                K=inv(sub(A,T,T))
                for p,i in enumerate(T):
                    for q,j in enumerate(T):J[i][j]=K[p][q]
            D=mm(mm(A,J),A);R=[[A[i][j]-D[i][j] for j in range(n)] for i in range(n)]
            Is.append(J);Ds.append(D);Rs.append(R);projections+=1
    EC=absmax(Cs);EI=absmax(Is)
    ED=mm(mm(EC,EI),EC)
    EQR=[[EC[i][j]+ED[i][j] for j in range(n)] for i in range(n)]
    Dmax=absmax(Ds);Rmax=absmax(Rs)
    assert all(Dmax[i][j]<=ED[i][j] and Rmax[i][j]<=EQR[i][j] for i,j in product(range(n),repeat=2))
    assert rc(Rmax)<=rc(EQR)<=rc(EC)+rc(EC)**2*rc(EI)
    row_controls+=1
    EB=absmax(Bs)
    bound=mm(EQR,EB)
    V=[]
    # Deliberately allow all combinations of actual coefficient rows and
    # selected covariances; the majorant is uniform even in this larger set.
    for R,b in product(Rs,Bs):V.append(mm(R,b));shifts+=1
    Vmax=absmax(V)
    assert all(Vmax[i][j]<=bound[i][j] for i,j in product(range(n),range(2*n)))
    assert rw(Vmax)<=(rc(EC)+rc(EC)**2*rc(EI))*rw(EB)
# Negative control for sup of rows interchange.
assert max(sum(x) for x in [[1,0],[0,1]])<sum(max(x) for x in zip([1,0],[0,1]))

# Exact sufficient gate at the actual uniform L-margin; F arithmetic.
# exp(x)-1 <= x/(1-x) <= 2x on 0<=x<=1/2 is a valid geometric-series upper.
gates=0;outside=0
for L,B in product([3,5,7,9],[1,10,100,500,1000]):
    gamma=F(2,L**3*(L**2-1));r=1-gamma**2/F(400)
    Rl=2*(L-1);KT=gamma/F(100)*L**4*6**4*(8*L+8);KQ=32*Rl*L**2
    delta=min(F(1,8*L),(1-r)/(2*KT),1/KQ)
    assert delta>0
    for mult in [F(0),F(1,7),F(1,2),F(1),F(2),F(3)]:
        a=mult*delta/B**4
        if B**4*a<=delta:
            assert a<=F(1,8*L)
            assert F(0)<=4*(L-1)*a<=F(1,2)
            exp_upper=lambda x:x/(1-x)
            for s in [1,max(1,B//4),B]:
                Nz=L**4*(4*s+2)**4
                eps=gamma/F(100)*Nz*(8*exp_upper(a)+exp_upper(4*(L-1)*a))
                eq=L**2*(2*s)**4*exp_upper(Rl*a)
                assert eps<=KT*B**4*a<=(1-r)/2
                assert eq<=KQ*B**4*a<=1
                assert r+eps<=(1+r)/2<1
                gates+=1
        else:outside+=1
print(f'PASS: {projections} all-read-set projected covariance controls, {row_controls} sup-before-sum uniform entry/row envelopes, {shifts} simultaneous residual-source shifts, 1 sup-order negative, {gates} exact sufficient grouped/endpoint gate controls, {outside} outside-test arithmetic fixtures (not physical failures)')
