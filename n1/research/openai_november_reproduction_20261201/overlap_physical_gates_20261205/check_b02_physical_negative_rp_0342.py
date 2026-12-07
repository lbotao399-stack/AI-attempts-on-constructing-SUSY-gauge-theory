from mpmath import iv
from itertools import product
iv.dps=45
sqrt=iv.sqrt
def c(x):return iv.mpc(x.real,-x.imag)
z=iv.mpc(sqrt(2+sqrt(2))/2,sqrt(2-sqrt(2))/2)
Z=[z**(2*j+1) for j in range(8)]
def adj(X): return iv.matrix([[c(X[j,i]) for j in range(X.rows)] for i in range(X.cols)])
def diag(v):return iv.matrix([[v[i] if i==j else 0 for j in range(len(v))]for i in range(len(v))])
def solve(q,y):return iv.matrix([[q[i,j]/(y[i]+y[j]) for j in range(16)] for i in range(16)])
def v(k0,t1,t2):
 return iv.matrix([[(iv.j*k0*(Z[j//2]**t1/Z[i//2]**t1-Z[j//2]**t2/Z[i//2]**t2)/8) if (i+j)%2 else 0 for j in range(16)]for i in range(16)])
total=iv.mpc(0)
for signs in product([1,-1],repeat=3):
 a=3-sum(signs)
 xs=[a-(c(z) if i%2==0 else z) for i,z in enumerate([w for w in Z for j in range(2)])]
 X=diag(xs)
 y=[sqrt((x*c(x)).real) for x in xs]
 U=diag([1/u for u in y])
 Xa=v(signs[0],1,2);Xb=v(signs[0],6,5)
 Qa=adj(X)*Xa+adj(Xa)*X;Qb=adj(X)*Xb+adj(Xb)*X
 Ya=solve(Qa,y);Yb=solve(Qb,y);Yab=solve(-Ya*Yb-Yb*Ya,y)
 Ua=-U*Ya*U;Ub=-U*Yb*U;Uab=U*Ya*U*Yb*U+U*Yb*U*Ya*U-U*Yab*U
 Ma=Xa*U+X*Ua;Mb=Xb*U+X*Ub;Mab=Xa*Ub+Xb*Ua+X*Uab
 W=diag([1/(1+x/u) for x,u in zip(xs,y)])
 K=W*Mab-W*Ma*W*Mb
 val=sum(K[i,i] for i in range(16)); print(signs,val)
 total+=val
print('sum',total,'full',2*total)
