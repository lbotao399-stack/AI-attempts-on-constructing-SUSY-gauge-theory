from sympy import Matrix, eye, zeros, Rational as Q, kronecker_product as K, diag
from random import Random
rng=Random(231)
Lt,Ls=3,2
I=eye(3)
def sh(L,wrap):
 p=zeros(3*L)
 for j in range(L-1):p[3*j:3*j+3,3*j+3:3*j+6]=I
 p[-3:,:3]=wrap
 assert p*p.T==eye(3*L)
 return p
R=diag(-1,-1,1)
n=0
for a in (Q(0),Q(1,3),Q(1),Q(5,2)):
 c,s=(1-a*a)/(1+a*a),2*a/(1+a*a)
 S=Matrix([[c,-s,0],[s,c,0],[0,0,1]])
 T=K(sh(Lt,-R),eye(Ls))
 X=K(eye(Lt),sh(Ls,S))
 # Reorder T from (time,color,space) to (time,space,color).
 perm=[(t*3+k)*Ls+x for t in range(Lt) for x in range(Ls) for k in range(3)]
 T=T.extract(perm,perm)
 M=eye(3*Lt*Ls)
 G=K(eye(Lt*Ls),diag((1-c)/Ls**2,(1-c)/Ls**2,Q(2,Lt**2)))
 Gt=(M-T**Lt).T*(M-T**Lt)/(2*Lt**2)
 Gx=(M-X**Ls).T*(M-X**Ls)/(2*Ls**2)
 assert Gt+Gx==G
 assert (min(G.diagonal())>0)==(a!=0)
 for _ in range(32):
  v=Matrix([rng.randint(-6,6) for _ in range(T.rows)])
  energy=v.T*(2*M-(T+T.T+X+X.T)/2)*v
  assert energy[0]>=(v.T*G*v)[0]
  n+=1
print('4 exact winding Grams; '+str(n)+' rational field tests; temporal-only rejection control reproduced')
