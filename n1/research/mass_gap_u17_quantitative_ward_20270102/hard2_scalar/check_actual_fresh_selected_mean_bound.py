from fractions import Fraction as Q
import random
r=random.Random(780)
# Exact finite full Gram including rows that cross principal window.
def solve(A, b):
  M=[list(row)+[x] for row,x in zip(A,b)]
  n=len(b)
  for j in range(n):
    k=next(k for k in range(j,n) if M[k][j])
    M[j],M[k]=M[k],M[j]
    q=M[j][j];M[j]=[x/q for x in M[j]]
    for i in range(n):
      if i!=j:
        q=M[i][j];M[i]=[x-q*y for x,y in zip(M[i],M[j])]
  return [row[-1] for row in M]
for _ in range(500):
  n=5;m=9
  L=[[Q(r.randrange(-3,4)) for j in range(n)] for i in range(m)]
  # positive original full Gram by explicit extra identity rows
  L += [[Q(i==j) for i in range(n)] for j in range(n)]
  f=[Q(r.randrange(-5,6),10) for _ in L]
  a0=[Q(r.randrange(-2,3),7) for _ in range(n)]
  v=[sum(x*y for x,y in zip(row,a0))+z for row,z in zip(L,f)]
  A=[[sum(row[i]*row[j] for row in L) for j in range(n)] for i in range(n)]
  jv=[sum(row[i]*z for row,z in zip(L,f)) for i in range(n)]
  O=sorted(r.sample(range(n),3)); i=r.choice(O)
  col=solve([[A[x][y] for y in O] for x in O],[Q(x==i) for x in O])
  mu=-sum(c*jv[x] for c,x in zip(col,O))
  residual=[sum(row[x]*z for row,z in zip(L,v)) for x in O]
  ext=[sum(A[x][y]*a0[y] for y in range(n) if y not in O) for x in O]
  assert mu-a0[i]==sum(c*(-z+w) for c,z,w in zip(col,residual,ext))
  R=max(sum(abs(x) for x in row) for row in L)
  C=max(sum(abs(row[x]) for row in L) for x in O)
  assert all(sum(abs(x) for x in A[i]) <= R*C for i in O)
  assert abs(mu-a0[i]) <= sum(abs(c) for c in col)*(C*max(map(abs,v))+R*C*max(map(abs,a0)))
print("PASS 500 exact actual full-touching-row Gram/own-window residual diagnostics")
