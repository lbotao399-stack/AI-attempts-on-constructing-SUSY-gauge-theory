"""Exact finite endpoint chain and cut-aligned owner geometry diagnostics."""
from fractions import Fraction as F
from itertools import product,permutations
N=0
# full original nonnegative half-entry matrices, exact rational chain sums.
for E in product((F(0),F(1,8),F(1,4)),repeat=4):
  for G in [(F(1),F(1,2),F(1,3),F(2,3)),(F(1,2),F(0),F(1,4),F(3,4))]:
    p=max(sum(E[2*i+j] for j in range(2)) for i in range(2))
    p=max(p,max(sum(E[2*i+j] for i in range(2)) for j in range(2)))
    q=max(sum(G[2*i+j] for j in range(2)) for i in range(2))
    q=max(q,max(sum(G[2*i+j] for i in range(2)) for j in range(2)))
    prices=[]
    for n in range(1,5):
      labels=[]
      for path in product(range(2),repeat=n+2):
        w=F(1)
        for j in range(n):w*=E[2*path[j]+path[j+1]]
        w*=G[2*path[n]+path[n+1]]
        labels.append((path,w))
      for i in range(2):
        left=sum(w for a,w in labels if a[0]==i)
        right=sum(w for a,w in labels if a[-1]==i)
        assert left<=p**n*q and right<=p**n*q
        distinct=sum(w for a,w in labels if a[0]==i or a[-1]==i)
        actual=sum(w*((a[0]==i)+(a[-1]==i)) for a,w in labels)
        assert distinct<=actual==left+right
        N+=1
# Old cut-aligned signed chart = actual native signed chart, stored negative predecessor.
cases=0
for period in (3,5,7):
  for perm in permutations(range(4)):
    inv=[perm.index(a) for a in range(4)]
    for signs in product((-1,1),repeat=4):
      for k in range(period):
        cut=tuple((k+j)%period for j in range(4))
        x=tuple((2*k+j*j)%period for j in range(4))
        pivot=tuple((j+1)%period for j in cut)
        paper=tuple((u+v)%period for u,v in zip(x,pivot))
        rot=tuple((pivot[j]+signs[inv[j]]*(paper[inv[j]]-pivot[inv[j]]))%period for j in range(4))
        native=tuple((rot[j]-pivot[j])%period for j in range(4))
        ideal=tuple(signs[inv[j]]*x[inv[j]]%period for j in range(4))
        assert native==ideal
        for i in range(4):
          old=list(rot);out=list(ideal)
          if signs[i]<0:
            old[perm[i]]=(old[perm[i]]-1)%period
            out[perm[i]]=(out[perm[i]]-1)%period
          assert tuple((old[j]-pivot[j])%period for j in range(4))==tuple(out)
          cases+=1
margin=0
for L,J in product((1,3,9,27),range(6,32)):
  P=(J+3)*L;r=200+12*(J+3)
  for cut in (0,L,L*r):
    cap=max(F(cut+4,L)+2,F(5*L+12*P,L)+2)
    assert 2*r+cap<=10*r
    margin+=1
print(f'PASS: {N} exact endpoint chain bounds, {cases} signed cut/stored-link cases, {margin} actual delayed no-inner margins')
