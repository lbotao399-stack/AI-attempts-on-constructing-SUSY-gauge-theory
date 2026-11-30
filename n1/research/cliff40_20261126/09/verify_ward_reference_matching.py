"""Exact finite algebra controls, not a physical lattice simulation."""
from fractions import Fraction as F
from random import Random
from itertools import product
rng=Random(143)
one={0:F(1)}

def add(*args):
    out={}
    for a in args:
        for m,c in a.items(): out[m]=out.get(m,F(0))+c
    return {m:c for m,c in out.items() if c}

def times(a,s):
    return {m:c*s for m,c in a.items() if c*s}

def mul(a,b):
    out={}
    for m,c in a.items():
        for n,d in b.items():
            if m&n: continue
            parity=sum((n&((1<<i)-1)).bit_count() for i in range(m.bit_length()) if m>>i&1)%2
            mn=m|n
            out[mn]=out.get(mn,F(0))+(-1 if parity else 1)*c*d
    return {m:c for m,c in out.items() if c}

def exp(a):
    assert 0 not in a
    out=p=one
    n=0
    while p:
        n+=1
        p=times(mul(p,a),F(1,n))
        out=add(out,p)
    return out

def log(a):
    assert a.get(0)==1
    x=add(a,{0:F(-1)})
    out={}; p=one; n=0
    while p:
        n+=1
        p=mul(p,x)
        out=add(out,times(p,F((-1)**(n-1),n)))
    return out

def gen(i): return {1<<i:F(1)}
def quad(A,inds):
    # A skew; sum i<j A_ij theta_i theta_j
    return add(*(times(mul(gen(inds[i]),gen(inds[j])),A[i][j])
                 for i in range(len(inds)) for j in range(i+1,len(inds))))

def tr(A):return list(map(list,zip(*A)))
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in tr(B)] for a in A]
def inv(A):
    n=len(A); a=[list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        k=next((k for k in range(i,n) if a[k][i]),None)
        if k is None:return None
        a[i],a[k]=a[k],a[i]; p=a[i][i]; a[i]=[x/p for x in a[i]]
        for j in range(n):
            if j==i:continue
            p=a[j][i]; a[j]=[x-p*y for x,y in zip(a[j],a[i])]
    return [row[n:] for row in a]
# Two retained, two canonical original sources, two Ward sources, four integrated.
ext=list(range(6)); inner=list(range(6,10)); top=sum(1<<i for i in inner)
chi=(0,1);eta=(2,3);zeta=(4,5)
def random_int():return F(rng.randint(-3,3),rng.randint(1,3))
def sample():
    while True:
        K=[[F(0)]*4 for _ in range(4)]
        for i in range(4):
            for j in range(i+1,4): K[i][j]=random_int();K[j][i]=-K[i][j]
        G=inv(K)
        if G is not None: break
    # Source rows include both ordinary fine-source rows and physical odd
    # current-like rows. Retained direct term stays in the full exponent.
    R=[[random_int() for _ in range(4)] for _ in range(6)]
    direct=times(mul(gen(0),gen(1)),random_int())
    lin=add(*(times(mul(gen(i),gen(j)),R[i][k]) for i in ext for k,j in enumerate(inner)))
    original=exp(add(times(quad(K,inner),-1),lin,direct))
    integral={m^top:c for m,c in original.items() if m&top==top}
    z=integral[0]
    assert z
    normalized=times(integral,F(1,z))
    S=mm(mm(R,G),tr(R))
    predicted=add(direct,times(quad(S,ext),-1))
    assert normalized==exp(predicted)
    # Four mixed eta-zeta entries equal exactly one ordered contact each,
    # not 1/2 and not opposite sign. Other blocks preserved.
    for i,j in product(eta,zeta):
        assert predicted.get((1<<i)|(1<<j),0)==-S[i][j]
    return normalized,predicted

contacts=0; mixtures=0; splitchecks=0; omission=0
for _ in range(35):
    E0,L0=sample(); E1,L1=sample(); contacts+=8
    a=F(rng.randint(1,6),7)
    Z=add(times(E0,a),times(E1,1-a))
    L=log(Z)
    degree2={m:c for m,c in L.items() if m.bit_count()==2}
    assert degree2==add(times(L0,a),times(L1,1-a))
    mixtures+=1
    # Choose arbitrary deterministic quadratic reference on chi and zeta.
    # Exact residual includes all other degree-two blocks and higher degrees.
    Qc=times(mul(gen(0),gen(1)),random_int())
    Qz=times(mul(gen(4),gen(5)),random_int())
    Q=add(Qc,Qz)
    res=mul(exp(times(Q,-1)),Z)
    assert res.get(0)==1
    assert mul(exp(Qc),mul(exp(Qz),res))==Z
    assert log(res)==add(L,times(Q,-1))
    mixed={m:c for m,c in L.items() if m.bit_count()==2 and m&12 and m&48}
    assert all(log(res).get(m)==c for m,c in mixed.items())
    if mixed:
        # negative control: remove an original mixed contact incorrectly.
        m,c=next(iter(mixed.items()))
        wrong=add(log(res),{m:-c})
        assert mul(exp(Q),exp(wrong))!=Z
        omission+=1
    splitchecks+=1

# A roster-dependent unit does not factor out even if one inserts its mean.
a=mul(gen(0),gen(1));b=mul(gen(2),gen(3));r=add(a,b)
roster=times(add(exp(r),exp(times(r,-1))),F(1,2))
assert roster==add(one,mul(a,b)) and roster!=exp({})

budgets=0; rejected=0
for p,d,o,e,r in product(range(0,17),[F(1,4),F(1),F(3)], [F(1,5),F(2)], [F(1),F(3),F(9)], [F(1,20),F(1,4),F(1,2),F(1),F(2)]):
    A=r*r*d; B=r*r*o
    upper=(e+sum(A**k for k in range(1,p+1)))*B
    if A<=F(1,2) and (e+1)*B<=F(1,2):
        assert upper<=F(1,2);budgets+=1
    else:
        rejected+=1
assert budgets and rejected and omission
print(f'PASS: {contacts} ordered mixed-contact controls, {mixtures} normalized full-degree-two mixtures, {splitchecks} exact full exterior inverse-factor/restoration controls, {omission} omitted-contact negatives, 1 roster-factorization negative, {budgets} admitted q_K half-budget controls and {rejected} unadmitted arithmetic fixtures (not physical failures)')
