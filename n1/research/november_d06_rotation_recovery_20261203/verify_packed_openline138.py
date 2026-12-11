from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
from hashlib import sha1

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
REPLAY=HERE.parents[2] if HERE.name=='november_d06_rotation_recovery_20261203' else ROOT/'r137_leads/replay_repo'
PINS={
'haar_ball_wilson_graphs.md':'be4e1b97b58210697fd03a5f1034b26dd486e17d',
'critical_mass_subpole_signed_chessboard.md':'f2f17d338387bba7ef075c905fcffe116fae9151',
'instantaneous_window137.md':'16cf5d7f282cb7628dad59de43e33822b77a3940',
'propagated_short137.md':'b4811570ede8878ce9fef37165e70deb24cce694',
'relative_poisson137.md':'e732279fef55e70e34c67af5a9b82a6676ac15c4',
}
for name,wanted in PINS.items():
    matches=[]
    for p in REPLAY.rglob(name):
        b=p.read_bytes()
        if sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==wanted: matches.append(p)
    assert matches,(name,wanted)

def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def zero(n,m=None): return [[F(0)]*(m or n) for _ in range(n)]
def mm(a,b):
    return [[sum((x*y for x,y in zip(row,col)),F(0)) for col in zip(*b)] for row in a]
def add(a,b): return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]
def mul(c,a): return [[c*x for x in row] for row in a]
def transpose(a): return [list(r) for r in zip(*a)]
def trace(a): return sum((r[i] for i,r in enumerate(a)),F(0))
def det(a):
    # Exact pivoted elimination.
    a=[r.copy() for r in a]; d=F(1); n=len(a)
    for k in range(n):
        p=next((i for i in range(k,n) if a[i][k]),None)
        if p is None:return F(0)
        if p!=k: a[p],a[k]=a[k],a[p];d=-d
        v=a[k][k]; d*=v
        for i in range(k+1,n):
            q=a[i][k]/v
            for j in range(k+1,n):a[i][j]-=q*a[k][j]
    return d
def block(a):return [[v for b in row for v in b[i]] for row in a for i in range(len(row[0]))]
def inv2(a):
    d=det(a);return [[a[1][1]/d,-a[0][1]/d],[-a[1][0]/d,a[0][0]/d]]
def psd2(a):return a[0][0]>=0 and a[1][1]>=0 and a[0][1]==a[1][0] and det(a)>=0
def is_bound(a,s):
    return psd2(add(mul(s*s,eye(2)),mul(-1,mm(transpose(a),a))))
def rot(c,d):return [[c,-d],[d,c]]
# Use fixed orthogonal reflection (noncommuting with rotation) at alternate
# cuts, to ensure no scalar reordering of factors.
s=F(3,5)
u=[rot(s,F(4,5)),rot(s,-F(4,5))]
ref=[[F(1),F(0)],[F(0),F(-1)]]
fixed=rot(F(5,13),F(12,13))
assert mm(u[0],ref)!=mm(ref,u[0])
def hol(bits):
    w=eye(2)
    for i,b in enumerate(bits):
        w=mm(mm(w,transpose(u[b]) if i%2 else u[b]),ref if i%2==0 else fixed)
    return w
support_checks=0
for n in range(1,7):
    for mask in range(1<<n):
        S=[i for i in range(n) if mask>>i&1]
        exp=zero(2); pos=zero(2); mean=F(0)
        for bits in product(range(2),repeat=n):
            # Scalar interaction reads exactly S (or subset), can be signed.
            a=F((-1)**sum(bits[i] for i in S),1+sum(bits[i] for i in S))
            exp=add(exp,mul(a/F(2**n),hol(bits)))
            b=a+1
            mean+=b/F(2**n)
            pos=add(pos,mul(b/F(2**n),hol(bits)))
        assert is_bound(exp,s**(n-len(S)))
        assert is_bound(pos,mean*s**(n-len(S)))
        support_checks+=1
# Exact block Schur factorization and trace power enumeration; no numerical
# log or floating exponent is used. Repeated walker start rotations are kept.
block_checks=0
walk_checks=0
for J in [2,3,4]:
  for trial in range(1,6):
    D=[]; A=[]
    for i in range(J):
        D.append([[F(1)+F(i+trial,20),F(i+1,50)],[F(trial,60),F(1)+F(i,30)]])
        A.append([[F(i+trial,40),F(trial,52)],[F(-i,33),F(i+1,45)]])
    G=[[zero(2) if i==j else [[F((i+1)*(j+2),101),F(-trial,93)],[F(j+trial,67),F(i-j,73)]] for j in range(J)] for i in range(J)]
    H=[[zero(2) if i==j else mm(mm(inv2(D[i]),G[i][j]),A[j]) for j in range(J)] for i in range(J)]
    M=[[D[i] if i==j else mm(G[i][j],A[j]) for j in range(J)] for i in range(J)]
    Q=[[eye(2) if i==j else H[i][j] for j in range(J)] for i in range(J)]
    p=F(1)
    for d in D:p*=det(d)
    assert det(block(M))==p*det(block(Q))
    block_checks+=1
    HB=block(H); P=eye(2*J)
    for k in range(1,6):
        P=mm(P,HB)
        z=F(0)
        for w in product(range(J),repeat=k):
            if any(w[l]==w[(l+1)%k] for l in range(k)):continue
            q=eye(2)
            for l in range(k):q=mm(q,H[w[l]][w[(l+1)%k]])
            z+=trace(q)
        assert z==trace(P)
        walk_checks+=1
# Deterministic scalar row-envelope via exhaustive directed walks, including
# repeated support, and exact geometric support-budget algebra.
row_checks=0
for J in (2,3,4):
    h=[[F(0) if i==j else F(1+i+j,100) for j in range(J)] for i in range(J)]
    rho=max(map(sum,h))
    for k in range(2,7):
        for first in range(J):
            total=F(0)
            for rest in product(range(J),repeat=k-1):
                w=(first,*rest); p=F(1)
                for l in range(k):p*=h[w[l]][w[(l+1)%k]]
                total+=p
            assert total<=rho**k
            row_checks+=1
for J in range(1,10):
  for n in range(1,6):
    for k in range(J+1):
      for r in range(k+1):
        assert s**(J-r)<=s**J*(1/s)**(k+n)
        row_checks+=1
# Positive shifted, finite polynomial test of the exact shared normalizer.
# Each factor (1+u_w) represents a once-truncated exponential; supports
# overlap and repeated walk lengths deliberately overcount their unions.
positive_checks=0
for n in range(2,7):
  for rep in range(1,5):
    walks=[(i,(i+1)%n) for i in range(n)]
    walks+=[(0,1,0,1)]*rep
    weighted=zero(2); z=F(0); zshift=F(0)
    for bits in product(range(2),repeat=n):
      a=F(1);b=F(1)
      for w in walks:
        mark=F(1+sum(bits[i] for i in w),50+rep)
        a*=1+mark; b*=1+mark*s**(-len(w))
      z+=a/F(2**n);zshift+=b/F(2**n)
      weighted=add(weighted,mul(a/F(2**n),hol(bits)))
    assert is_bound(weighted,s**n*zshift)
    assert is_bound(mul(1/z,weighted),s**n*zshift/z)
    positive_checks+=1
for frac in (F(1,2),F(3,5),F(7,8),F(21,22),F(100,101)):
    for k in range(1,100):
        assert 1-frac**k <= k*(1-frac)
        assert frac**(-k)-1 <=k*(1-frac)*frac**(-k)
        positive_checks+=1
print(f'{positive_checks} positive-weight common-normalizer and relative-loss checks')
print(f'{len(PINS)} actual source pins; {support_checks} noncommuting support contraction cases; {block_checks} exact determinant block factorizations; {walk_checks} exact trace-enumeration identities; {row_checks} walk-row/support exponent bounds')
