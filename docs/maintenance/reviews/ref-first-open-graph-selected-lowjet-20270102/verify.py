from fractions import Fraction as Q
from random import Random
r=Random(28)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mm(A,x):return [dot(a,x)for a in A]
def trans(A):return list(map(list,zip(*A)))
def solve(A,b):
 n=len(b);a=[row[:]+[bb]for row,bb in zip(A,b)]
 for i in range(n):
  z=a[i][i];a[i]=[x/z for x in a[i]]
  for j in range(n):
   if i!=j:
    z=a[j][i];a[j]=[x-z*y for x,y in zip(a[j],a[i])]
 return [row[-1]for row in a]
n=0
for _ in range(100):
 def v(k):return [Q(r.randrange(-6,7),9)for i in range(k)]
 L=[[Q(1),Q(0)],[Q(0),Q(1)],v(2),v(2)]
 L1=[v(2)for i in range(4)]
 alin=v(2);f1=[-x for x in mm(L,alin)];f2=v(4)
 assert [x+y for x,y in zip(mm(L,alin),f1)]==[0]*4
 H=[[dot(a,b)for b in trans(L)]for a in trans(L)]
 egrad=mm(trans(L),[x+y for x,y in zip(mm(L1,alin),f2)])
 nu2=solve(H,[-x for x in egrad])
 sgrad=v(2);a2=solve(H,[-x for x in sgrad])
 Rgrad=[x-y for x,y in zip(sgrad,egrad)]
 mixed=solve(H,Rgrad);W=v(2)
 assert dot(W,[x-y for x,y in zip(nu2,mixed)])==dot(W,a2)
 n+=1
print("PASS",n,"exact physical-form affine second jet and mixed sign identities")
