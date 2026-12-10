#!/usr/bin/env python3
"""Exact finite clock interpolation/factorization fixtures; not a gauge simulation."""
from fractions import Fraction as F
from math import factorial, comb
from itertools import product

def poly_add(a,b):
    c=[F(0)]*max(len(a),len(b))
    for i,v in enumerate(a): c[i]+=v
    for i,v in enumerate(b): c[i]+=v
    return c

def poly_scale(a,b): return [v*b for v in a]

def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b): c[i+j]+=v*w
    return c

def evalp(a,x):
    s=F(0)
    for v in reversed(a): s=s*x+v
    return s

def divroot(a,x):
    q=[F(0)]*(len(a)-1)
    q[-1]=a[-1]
    for j in range(len(q)-2,-1,-1): q[j]=a[j+1]+x*q[j+1]
    assert a[0]+x*q[0]==0
    return q

def prod(xs):
    y=F(1)
    for x in xs:y*=x
    return y

def cheb(L):
    T=[[F(1)],[F(0),F(1)]]
    for j in range(2,L+1):
        T.append(poly_add([F(0)]+poly_scale(T[-1],2),poly_scale(T[-2],-1)))
    return T

def coeff(nodes,r,j):
    return (-nodes[j])**(r-1)*prod(nodes)/prod(nodes[i]-nodes[j] for i in range(len(nodes)) if i!=j)

def ideal(L,r,j):
    return F((-1)**(r-1+j-1)*2*j**(2*r)*factorial(L)**2,
             factorial(L-j)*factorial(L+j))

def band(nodes,r,t):
    return t**r*prod(z/(z+t) for z in nodes)

cases=moments=partials=roots=checks=filters=tails=0
for L in (3,4,5,6,8,10,12,16,20):
  T=cheb(L)
  for epsilon in (F(1,2**19),F(1,2**23)):
    c0=1-epsilon
    cos_nodes=[evalp(T[j],c0) for j in range(L+1)]
    nodes=[(1-cos_nodes[j])/epsilon for j in range(1,L+1)]
    assert all(nodes[j]>0 and 0<cos_nodes[j+1]<=1 for j in range(L))
    assert sorted(set(nodes))==nodes
    for r in range(1,min(4,L-1)+1):
      cs=[coeff(nodes,r,j) for j in range(L)]
      for j,c in enumerate(cs,1):
        ci=ideal(L,r,j)
        assert coeff([F(k*k) for k in range(1,L+1)],r,j-1)==ci
        assert F(1,2)<=abs(c/ci)<=2
        assert abs(c)<=4*j**(2*r)
        checks+=1
      assert abs(cs[-1])*2**(L-1)<=2*L**(2*r)*(2*L+1)*F(1,2**L)
      for v in range(L-r):
        assert sum(c*z**v for c,z in zip(cs,nodes))==0
        moments+=1
      for t in (F(0),F(1,1024),F(1,11),F(1),F(3),F(12),F(1024)):
        v=band(nodes,r,t)
        assert v>=0 and sum(c*t/(t+z) for c,z in zip(cs,nodes))==v
        partials+=1
        assert v<=t**r
        if t>0:
          assert v<=t**(r-L)*(max(nodes))**L
          tails+=1
      P=[F(0)]*(L+1)
      for j,c in enumerate(cs,1):
        P=poly_add(P,poly_scale(T[j],c))
      alpha=F(2**(L-1))*cs[-1]
      assert len(P)==L+1 and P[-1]==alpha
      Q=[v/alpha for v in P]
      R=[F(1)]
      for xk in cos_nodes[:L-r]:
        Q=divroot(Q,xk)
        R=mul(R,[-xk,F(1)])
        roots+=1
      assert Q[-1]==1 and len(Q)==r+1 and mul(Q,R)==[v/alpha for v in P]
      if r==1:
        lam=-sum(cos_nodes[:L-1])-cs[-2]/(2*cs[-1])
        assert Q==[-lam,F(1)]
      # Exact root/quotient majorization on a rational cos-grid in [0,1],
      # equivalent to |u*t mod 2pi|<=pi/2 on the clock.
      qnorm=sum(abs(q) for q in Q)
      assert qnorm <= (2**(4*r+4))*L**r
      for x in [F(k,16) for k in range(17)]:
        v=evalp(P,x)
        assert v == alpha*evalp(Q,x)*prod(x-z for z in cos_nodes[:L-r])
        assert abs(v) <= abs(alpha)*qnorm
        assert abs(v) <= (2**(4*r+7))*L**(3*r+1)*F(1,2**(L-r))
        checks+=1
      # Actual-type DC spectral identity fixture: constant contact and
      # static u=0 atom excluded. All nonzero nodes sample same positive measure.
      ts=[F(1,32),F(1,2),F(1),F(7),F(64)]
      ws=[F(2,3),F(5,9),F(7,13),F(1,5),F(2,17)]
      H=[F(149,13)+sum(w*t/(t+z) for w,t in zip(ws,ts)) for z in nodes]
      rhs=sum(w*band(nodes,r,t) for w,t in zip(ws,ts))
      assert rhs>0 and sum(c*h for c,h in zip(cs,H))==rhs
      filters+=1
      cases+=1
print(f"PASS exact neutral clock {cases} rational lattice-node/order cases; {moments} vanishing moments, {partials} partial fractions, {roots} exact roots, {checks} ideal/factor envelope checks, {filters} positive band/contact checks, {tails} IR/UV inequalities.")
