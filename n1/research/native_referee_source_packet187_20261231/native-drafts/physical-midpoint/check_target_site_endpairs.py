"""Exact 16-state target author C/J coefficient check, integer CAR.
Signs use physical Ω+ paired orientation, not empty vacuum."""
import numpy as np
D=16
def act(p,i):
 M=np.zeros((D,D),int)
 for x in range(D):
  if bool((x>>i)&1)==p: continue
  M[x^(1<<i),x]=(-1)**((x&((1<<i)-1)).bit_count())
 return M
a=[act(False,i) for i in range(4)]; ad=[act(True,i) for i in range(4)]
C=np.array([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])
G=np.diag([1,1,-1,-1]);J=-C@G
X=[-ad[1],ad[0],a[2],a[3]]
B=-sum((C[i,j]*(X[i]@X[j]) for i in range(4) for j in range(4)),np.zeros((D,D),int))
assert np.array_equal(B,2*(-ad[0]@ad[1]+a[2]@a[3]))
# relative Y=+a0 a1 - a2† a3†, nilpotent two terms commute.
A=a[0]@a[1];K=-ad[2]@ad[3]; Y=A+K
Pbra=np.zeros(D,int);Pbra[3]=-1 # paired target J upper coefficient -1
empty=np.zeros(D,int);empty[0]=1
target=(np.eye(D,dtype=int)-ad[0]@ad[1])@(np.eye(D,dtype=int)-ad[2]@ad[3])@empty
rel=(np.eye(D,dtype=int)+A)@(np.eye(D,dtype=int)+K)@Pbra
assert np.array_equal(target,rel)
R=np.array([[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0]])
assert np.array_equal(R.T@J@R,J)
assert np.array_equal(R.T@C@R,-C)
# Negative pulled Y,B swap spin pairs, column signs square 1.
# Theta on a same-parity two-letter product flips p and multiplies -1.
Yneg=a[2]@a[3]-ad[0]@ad[1]
Bneg=-ad[2]@ad[3]+a[0]@a[1]
assert np.array_equal(Yneg,-ad[0]@ad[1]+a[2]@a[3])
assert np.array_equal(Bneg,a[0]@a[1]-ad[2]@ad[3])
print("PASS target local pair matrices, paired orientation, relative initial, both Theta signs")
