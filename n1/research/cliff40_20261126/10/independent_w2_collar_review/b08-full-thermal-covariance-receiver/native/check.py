from fractions import Fraction as Q
# Exact rational kernel identities; two-state Clifford spin subblocks test real Hermitian pairing.
dot=lambda u,v:sum(x*y for x,y in zip(u,v))
gam=lambda u:(u[0],-u[1])
cases=[
 ([(1,0),(1,0)],[(1,0),(2,0)],[Q(2),Q(3)],[Q(3,2),Q(5,4)]),
 ([(1,1)],[(1,-1)],[Q(3)],[Q(2)]),
 ([(1,1),(1,2)],[(2,-1),(3,1)],[Q(3,2),Q(1,7)],[Q(5,3),Q(13,6)])]
for U,V,a,r in cases:
 S=sum(w*dot(u,u) for w,u in zip(a,U))
 A=sum(w*dot(u,v) for w,u,v in zip(a,U,V))
 C0=sum(w*t*dot(gam(u),u) for w,t,u in zip(a,r,U))
 C1=sum(w*t*dot(gam(u),v) for w,t,u,v in zip(a,r,U,V))
 p=[w*dot(u,u)/S for w,u in zip(a,U)]
 x=[Q(dot(u,v),dot(u,u)) for u,v in zip(U,V)]
 y=[Q(dot(gam(u),u),dot(u,u)) for u in U]
 z=[Q(dot(gam(u),v),dot(u,u)) for u,v in zip(U,V)]
 q=[t*s for t,s in zip(r,y)]
 L=sum(pj*pk*(xj-xk)*(qj-qk) for pj,xj,qj in zip(p,x,q) for pk,xk,qk in zip(p,x,q))/2
 T=sum(w*t*(zz-xx*yy) for w,t,xx,yy,zz in zip(p,r,x,y,z))
 assert L+T==(S*C1-A*C0)/S**2 
 for u,v,xj,yj,zj in zip(U,V,x,y,z):
  R2=Q(dot(v,v),dot(u,u))-xj*xj
  assert (zj-xj*yj)**2 <= (1-yj*yj)*R2
 if len(U)==1:assert L==0 and T!=0
 if all(dot(u,u)==u[0]**2 for u in U):assert L!=0 and T==0
print('exact same-transition longitudinal cancellation; offdiagonal covariance and true transverse spin survive separately')
