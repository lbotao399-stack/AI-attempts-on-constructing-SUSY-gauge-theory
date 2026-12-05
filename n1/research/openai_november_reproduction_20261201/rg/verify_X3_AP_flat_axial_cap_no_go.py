#!/usr/bin/env python3
"""Exact finite controls for original-AP cap trace and graph form algebra."""
from sympy import Matrix, Rational as R, eye, zeros, trace
from itertools import combinations,product
cnt={}
def check(tag,x):
 assert x,tag
 cnt[tag]=cnt.get(tag,0)+1
def hs2(a): return trace(a.T*a)
def psd(a):
 assert a==a.T
 return all(a.extract(s,s).det()>=0 for j in range(1,a.rows+1)
            for s in combinations(range(a.rows),j))
for N in range(3,41):
 sel=set(range(0,2*(N//2),2))
 check("periodic_private_density",3*len(sel)>=N)
 for y in range(N):
  if y in sel: check("periodic_private_exclusion",(y-1)%N not in sel and (y+1)%N not in sel)
# Finite positive convolution, diagonal multiplier, exact trace upper.
K=Matrix([[R(4,5),R(1,5),0,0],[R(1,5),R(4,5),0,0],
          [0,0,R(4,5),R(1,5)],[0,0,R(1,5),R(4,5)]])
for n in range(1,9):
 d=Matrix.diag(1,R(n,9),R(n+1,9),R(n+2,10));A=d*d
 T=d*K*d # 0<=T<=I; exact normalized toy-slice variant.
 Q=Matrix.diag(0,1,0,1);P=eye(4)-Q
 J=eye(4).extract(range(4),[0,2])
 O=Matrix([[0,0,1,2],[0,0,2,1],[1,2,0,0],[2,1,0,0]])
 check("kinetic_edge_split",eye(4)-T==(eye(4)-A)+d*(eye(4)-K)*d)
 for G,H in [(P,P),(P,Q),(Q,Q)]:
  check("positive_kinetic_trace_upper",trace(G*T)<=trace(G*K))
  for u,v in [(1,1),(1,2),(2,1),(2,2)]:
   w=2*(u+v);Z=trace(T**w)
   pg=trace(G*T**w)/Z;ph=trace(H*T**w)/Z
   # This is the same exact single-T ceiling, here with upper Λ=1.
   check("same_native_trace_domination",trace(G*T**w)<=trace(G*T))
   C=hs2(G*T**u*O*T**v*H)/Z
   # Frobenius² is only a safe finite upper on ||O||² for this replay.
   check("same_native_two_arc_holder", C**w<=hs2(O)**w*pg**(2*u)*ph**(2*v))
   wp=w+4; Zp=trace(T**wp); Jpad=T*O*T
   pgp=trace(G*T**wp)/Zp; php=trace(H*T**wp)/Zp
   Cp=hs2(G*T**u*Jpad*T**v*H)/Zp
   check("same_native_padded_holder",Cp**wp<=hs2(O)**wp*(trace(T**(wp//2))/Zp)**4*pgp**(2*u)*php**(2*v))
 for w in range(1,10):
  B=J.T*T**w*J;E=J.T*T**(2*w)*J-B*B
  check("return_positive",psd(E))
  check("return_form_bound",psd(w*J.T*(eye(4)-T)*J-E))
  check("return_identity",E==(Q*T**w*J).T*(Q*T**w*J))
  for k in range(21):
   s=R(k,20)
   check("scalar_return_bound",(1-s**w)**2<=w*(1-s))
# Positive conditional-product one-step cap estimate on a finite circle.
weights=[R(5,11),R(2,11),R(1,11),R(1,11),R(2,11)]
for u,v,c,d in product(range(5),repeat=4):
 accum=sum(weights[(x-u)%5]*weights[(y-v)%5] for x,y in product(range(5),repeat=2)
           if (x+c)%5 in (0,1) and (y+d)%5 in (0,1))
 check("one_step_exclusive_cap_schur",accum<=(2*max(weights))**2)
print(cnt,"total",sum(cnt.values()))

