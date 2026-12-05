#!/usr/bin/env python3
"""Exact positive transfer/odd source replay plus transport/Fock isometry."""
from sympy import Matrix, Rational as R, eye, zeros, trace, sqrt, expand
from itertools import product,combinations
counts={}
def eq(tag,a,b):
 assert a==b,(tag,a,b)
 counts[tag]=counts.get(tag,0)+1
def hs2(a): return trace(a.T*a)
def pair(a,b): return trace(a.T*b)
rot=[Matrix([[1,0,0],[0,R(3,5),-R(4,5)],[0,R(4,5),R(3,5)]]),
     Matrix([[R(5,13),0,R(12,13)],[0,1,0],[-R(12,13),0,R(5,13)]]),
     Matrix([[R(3,5),-R(4,5),0],[R(4,5),R(3,5),0],[0,0,1]])]
P=[]; Pg=[]; g0=rot[0]*rot[2]
for i,j,k in product(range(3),repeat=3):
 u=rot[0]**i*rot[1]**j*rot[2]**k
 gx=rot[2]**(i+j)*rot[0]**(j+k)
 P.append(u);Pg.append(gx*u*g0.T)
 eq("gauge_covariant_row",Pg[-1]*g0,gx*P[-1])
Jone=Matrix.vstack(*P)/sqrt(27)
eq("one_particle_isometry",Jone.T*Jone,eye(3))
# Check wedge inner products directly on transported rows for degree two.
pairs=list(combinations(range(3),2))
gram=zeros(3)
for loc in combinations(range(Jone.rows),2):
 vec=Matrix([Jone.extract(loc,p).det() for p in pairs])
 gram+=vec*vec.T
eq("fock_isometry_wedge2",gram,eye(3))

J=Matrix([[R(3,5),0,0,0],[R(4,5),0,0,0],[0,1,0,0],
          [0,0,R(5,13),0],[0,0,R(12,13),0],[0,0,0,1]])
J2=Matrix([[R(3,5),0],[R(4,5),0],[0,R(5,13)],[0,R(12,13)]])
P1=J*J.T;P2=J*J2*J2.T*J.T;Q=eye(6)-P1
eq("exact_projector",P1*P1,P1)
eq("exact_projector",P1*P2,P2)
eq("exact_projector",P2*P1,P2)
for n in range(1,10):
 a=Matrix([[n+3,1,2],[2,n+4,-1],[n,3,1]])
 b=Matrix([[1,2,n+2],[-n,1,2],[1,n+3,1]])
 T=Matrix.diag(a.T*a,b.T*b)/10
 W=Matrix([[1,n,2],[-n,3,1],[3,1,0]])
 O=zeros(3).row_join(W).col_join(W.T.row_join(zeros(3)))
 y=Matrix([[0,0,1,2],[0,0,2,-1],[1,2,0,0],[2,-1,0,0]])
 for u,v in [(1,1),(1,2),(2,3),(3,2)]:
  Tu=T**u;Tv=T**v
  X=Tu*O*Tv;Z=trace(T**(2*(u+v)))
  eq("native_AP_two_arc",hs2(X),trace(T**(2*u)*O*T**(2*v)*O.T))
  BX=J.T*X*J;Bu=J.T*Tu*J;Bv=J.T*Tv*J;Oc=J.T*O*J
  e1=J.T*Tu*Q*O*Tv*J
  e2=Bu*J.T*O*Q*Tv*J
  eq("actual_odd_omitted_histories",BX-Bu*Oc*Bv,e1+e2)
  z1=Q*Tu*J*y; w1=Q*O*Tv*J; z2=Q*O.T*J*Bu*y; w2=Q*Tv*J
  eq("native_left_arc_trace",pair(y,e1),pair(z1,w1))
  eq("native_right_arc_trace",pair(y,e2),pair(z2,w2))
  eq("first_hs_CS",pair(z1,w1)**2<=hs2(z1)*hs2(w1),True)
  eq("second_hs_CS",pair(z2,w2)**2<=hs2(z2)*hs2(w2),True)
  eq("same_history_return",J.T*T**(u+v)*J-Bu*Bv,(Q*Tu*J).T*(Q*Tv*J))
  eq("normalized_odd_lower_witness",pair(y,BX)**2/(Z*hs2(y))<=hs2(X)/Z,True)
  xp=P1*X*P1;yp=P2*X*P2
  eq("quadratic_nested_loss",hs2(yp),hs2(X)-hs2(X-xp)-hs2(xp-yp))
  r=P1-P2
  eq("three_loss_blocks",hs2(xp-yp),hs2(r*X*P2)+hs2(P2*X*r)+hs2(r*X*r))

# A finite compressed CAR block model: complete O is odd and block diagonal
# for the coarse projection; its hidden sector remains nonzero.
Wpolar=Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])
absY=Matrix.diag(1,2,0,0);Y=Wpolar*absY
absYstar=Wpolar*absY*Wpolar.T
Oc=Matrix([[0,0,1,2],[0,0,3,-1],[1,3,0,0],[2,-1,0,0]])
for n in range(1,10):
 hidden=Q*O*Q
 Source=J*Oc*J.T+hidden
 eq("lifted_source_intertwines",Source*J,J*Oc)
 eq("lifted_source_intertwines_adjoint",Source.T*J,J*Oc.T)
 a=Matrix([[n+3,1,2],[2,n+4,-1],[n,3,1]])
 b=Matrix([[1,2,n+2],[-n,1,2],[1,n+3,1]])
 T=Matrix.diag(a.T*a,b.T*b)/10
 for u,v in [(1,1),(1,2),(2,3),(3,2)]:
  Tu=T**u; Tv=T**v; Bu=J.T*Tu*J; Bv=J.T*Tv*J
  Lu=Q*Tu*J; Lv=Q*Tv*J
  Ex=J.T*T**(2*u)*J-Bu**2; Ey=J.T*T**(2*v)*J-Bv**2
  R=J.T*Tu*Source*Tv*J-Bu*Oc*Bv
  eq("bilateral_error_only",R,Lu.T*Source*Lv)
  eq("native_return_gram",Ex,Lu.T*Lu)
  eq("native_return_gram",Ey,Lv.T*Lv)
  eq("polar_weighted_error",pair(Y,R)**2<=hs2(Source)*trace(absYstar*Ex)*trace(absY*Ey),True)
print(counts, "total",sum(counts.values()))

