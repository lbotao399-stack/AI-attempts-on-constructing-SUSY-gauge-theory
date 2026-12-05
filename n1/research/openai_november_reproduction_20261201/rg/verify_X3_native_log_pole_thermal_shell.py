#!/usr/bin/env python3
"""Exact gauge/recurrence/SU(2) spin-color fixture, no unrestricted gauge forecast."""
import numpy as np
from itertools import product
from sympy import Matrix, Rational as R, eye, zeros, expand, symbols, primitive_root
counts={}
def ck(k,a):
 assert bool(a),k
 counts[k]=counts.get(k,0)+1
c,s=symbols('c s')
def quat(u,v):
 a,x,y,z=u;b,p,q,r=v
 return tuple(expand(v) for v in (a*b-x*p-y*q-z*r,a*p+x*b+y*r-z*q,a*q-x*r+y*b+z*p,a*r+x*q-y*p+z*b))
def qs(qs):
 from functools import reduce
 return reduce(quat,qs)
u,v,ui,vi=(c,s,0,0),(c,0,s,0),(c,-s,0,0),(c,0,-s,0)
L=[qs(x) for x in [(u,v,ui,vi),(v,ui,vi,u),(ui,vi,u,v),(vi,u,v,ui)]]
ck("clover_exact", all(expand(sum(x[d] for x in L)-[0,0,8*c*c*s*s][d-1])==0 for d in (1,2,3)))
C2,S2=symbols("C2 S2")
v,vi=(C2,0,S2,0),(C2,0,-S2,0)
L=[qs(x) for x in [(u,v,ui,vi),(v,ui,vi,u),(ui,vi,u,v),(vi,u,v,ui)]]
for d in (1,2,3):ck("unequal_clover_exact",expand(sum(x[d] for x in L)-[0,0,8*c*s*C2*S2][d-1])==0)
p=1009
ii=next(k for k in range(p) if k*k%p==p-1)
rat=lambda a,b:a*pow(b,-1,p)%p
i3=np.eye(3,dtype=np.int64);i4=np.eye(4,dtype=np.int64)
g1=np.array([[0,0,0,-ii],[0,0,-ii,0],[0,ii,0,0],[ii,0,0,0]],dtype=np.int64)
g2=np.array([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],dtype=np.int64)
g3=np.array([[0,0,-ii,0],[0,0,0,ii],[ii,0,0,0],[0,-ii,0,0]],dtype=np.int64)
g4=np.array([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]],dtype=np.int64)
L1=np.array([[0,0,0],[0,0,-1],[0,1,0]],dtype=np.int64)
L2=np.array([[0,0,1],[0,0,0],[-1,0,0]],dtype=np.int64)
L3=np.array([[0,-1,0],[1,0,0],[0,0,0]],dtype=np.int64)
e=np.array([1,0,1,0],dtype=np.int64)
col=np.kron(e,[1,ii,0])%p;row=np.kron(e,[1,-ii,0])*rat(1,4)%p
ck("spin_extremal", np.array_equal(g1@g2@e%p,ii*e%p) and np.array_equal(g4@e,e))
ellbar=e@g3%p
current_mixing=g1-ii*g2
ck("original_current_color3_cancels",np.all(ellbar@g1@g2@current_mixing%p==0))
ck("original_current_exact_color1",np.array_equal(ellbar@g2@g3@current_mixing%p,2*ii*e%p))
ck("original_current_exact_color2",np.array_equal(ellbar@g3@g1@current_mixing%p,2*e%p))
plus=np.kron((i4+g4)*rat(1,2)%p,i3)
minus=np.kron((i4-g4)*rat(1,2)%p,i3)
def solve(A,RHS):
 A=np.column_stack([A,RHS]).astype(np.int64)%p
 for k in range(len(A)):
  js=np.flatnonzero(A[k:,k])
  if not len(js): return None
  j=k+js[0]
  if j!=k:A[[k,j]]=A[[j,k]]
  A[k,k:]=A[k,k:]*pow(int(A[k,k]),-1,p)%p
  rr=A[:,k].copy();rr[k]=0
  A[:,k:]=(A[:,k:]-rr[:,None]*A[k,k:])%p
 return A[:,len(A):]
for n in [6,12,18,24,30,36]:
 for qnum,qden in [(1,10),(3,17),(2,19)]:
  t=rat(qnum,qden);co=rat(1-t*t,1+t*t);si=rat(2*t,1+t*t);a=(1-co)%p
  K=(si*(np.kron(g1,L1)+np.kron(g2,L2)))%p
  ck("native_extremal_kinetic_zero", np.all(K@col%p==0))
  for mu in [0,1,-1]:
   delta=rat(mu,n);D=np.zeros((12*n,12*n),dtype=np.int64)
   H=np.kron(i4, np.diag([1+delta,1+delta,1+delta+a]))+K
   for t0 in range(n):
    sl=slice(12*t0,12*(t0+1))
    D[sl,sl]+=H
    jm=(t0-1)%n;jp=(t0+1)%n
    D[sl,12*jm:12*(jm+1)]+=(-1 if t0 else 1)*plus
    D[sl,12*jp:12*(jp+1)]+=(-1 if t0<n-1 else 1)*minus
   source=np.zeros(12*n,dtype=np.int64);source[:12]=col
   if n in (6,36) and mu==0:
    zz=int(pow(int(primitive_root(p)),(p-1)//n,p));zi=pow(zz,-1,p)
    co3=rat(zz+zi,2);si3=rat(zz-zi,2*ii);a3=(1-co3)%p
    R3=(i3+si3*L3+a3*(L3@L3))%p
    ck("physical_smear_periodic",pow(zz,n,p)==1 and pow(zz,n//2,p)!=1)
    ck("locked_covariant_third_hop",np.array_equal(zz*R3@np.array([1,ii,0])%p,np.array([1,ii,0])))
    H3=(np.kron(i4,i3-(zz*R3+zi*R3.T)*rat(1,2))+np.kron(g3,(zz*R3-zi*R3.T)*rat(1,2)))%p
    ck("zero_extra_D_on_real_current_pin",np.all(H3@col%p==0))
    D3=D+np.kron(np.eye(n,dtype=np.int64),H3)
    cur=solve(D3,source)
    if cur is not None: 
      propagated=int(row@cur[12*(n//3):12*(n//3+1),0])%p
      f=si*si3%p
      ck("original_current_actual_band_reading",(8*f*f*propagated-4*f*f)%p==0)
    # All-but-mark-slices homogeneous thermal drift at the SAME original mass.
    ds=np.array(D3,copy=True); rclock=n//3
    tn=rat(2*qnum,qden);con=rat(1-tn*tn,1+tn*tn);sin=rat(2*tn,1+tn*tn);an=(1-con)%p
    invs=[]
    for zt in range(n):
     moved=zt not in (0,rclock)
     invs.append(pow(int((1+((an-a) if moved else 0))%p),-1,p))
     if moved:
      dl=np.kron(i4,np.diag([an-a,an-a,2*(an-a)]))+(sin-si)*(np.kron(g1,L1)+np.kron(g2,L2))
      sl=slice(12*zt,12*(zt+1));ds[sl,sl]+=dl%p
    prod=lambda v:__import__("functools").reduce(lambda a,b:a*b%p,v,1)
    expect=rat(prod(invs[:rclock+1]),1+prod(invs))
    drifting=solve(ds,source)
    if drifting is not None:
      ck("all_time_drift_original_mark_AP_product",int(row@drifting[12*rclock:12*(rclock+1),0])%p==expect)
   out=solve(D,source)
   if out is None: continue # accidental finite-field pole, not real thermal spectrum
   for r in [0,n//3,n//2,n-1]:
    k=(r+1)
    ex=pow(int((1+delta)**1%p),k,p)
    ex=rat(1,ex*((1+pow(int((1+delta)%p),-n,p))%p))
    ck("full_AP_matrix_band_component", int(row@out[12*r:12*(r+1),0])%p==ex)
   # A genuine algebraic supported Schur update, tested against the forward full coefficient.
   E=list(range(12,36));V=np.zeros((len(E),len(E)),dtype=np.int64)
   for k in range(len(E)-1):
    V[k,k+1]=(k+1)*3;V[k+1,k]=(5*k+3)%p
   inj=np.eye(12*n,dtype=np.int64)[:,E]
   GE=solve(D,inj)
   sub=solve(np.eye(len(E),dtype=np.int64)+GE[E,:]@V,out[E,:])
   Dtilt=D.copy();Dtilt[np.ix_(E,E)] +=V
   brute=solve(Dtilt,source)
   if sub is not None and brute is not None:
    ck("all_endpoint_resolvent", np.array_equal(brute,(out-GE@V@sub)%p))
   # Actual homogeneous SU(2) shell rotations on two time levels.
   if n in (6,36) and mu==0:
    old=(i3+si*L1+a*(L1@L1))%p
    V=np.zeros((24,24),dtype=np.int64)
    for jj in range(2):
     z=rat(jj+1,29); a3=rat(2*z*z,1+z*z); s3=rat(2*z,1+z*z)
     new=old@(i3+s3*L3+a3*(L3@L3))%p
     ck("physical_shell_SO3",np.array_equal(new.T@new%p,i3))
     dw=(old+old.T-new-new.T)*rat(1,2)%p
     dk=(new-new.T-old+old.T)*rat(1,2)%p
     V[12*jj:12*(jj+1),12*jj:12*(jj+1)]=(np.kron(i4,dw)+np.kron(g1,dk))%p
    sub=solve(np.eye(len(E),dtype=np.int64)+GE[E,:]@V,out[E,:])
    Dtilt=D.copy();Dtilt[np.ix_(E,E)] +=V
    brute=solve(Dtilt,source)
    if sub is not None and brute is not None:
     ck("physical_shell_native_source",np.array_equal(brute,(out-GE@V@sub)%p))
# True AP driven static transfer recurrence, including time AP wrap.
for N in [4,6,8]:
 for B,C in [(R(3,2),R(1,3)),(R(5,4),R(-2,5)),(R(7,8),R(3,7))]:
  M=Matrix([[1/B,-C/B],[-C/B,B+C*C/B]])
  inp=Matrix([R(2,3),R(1,5)]); mf=Matrix([inp[0]/B,-C*inp[0]/B-inp[1]])
  ef=(eye(2)+M**N).inv()*mf
  z={j+1:M**j*ef for j in range(N)};z[0]=-z[N]
  us=[z[j+1][0] for j in range(N)];vs=[z[j][1] for j in range(N)]
  for j in range(N):
   p0=us[j-1] if j else -us[-1];n0=vs[j+1] if j<N-1 else -vs[0]
   ck("static_AP_positive_recurrence",B*us[j]+C*vs[j]-p0==(inp[0] if j==0 else 0))
   ck("static_AP_positive_recurrence",-C*us[j]+B*vs[j]-n0==(inp[1] if j==0 else 0))
# Ordered-tree spatial 3^3 hidden stiffness geometry.
for direction,cap in enumerate([4,2,0]):
 vals=[]
 for x in product(range(3),repeat=3):
  if x[direction]<2:
   vals.append(sum(x[direction+1:]))
   ck("hidden_tree_path_swaps",vals[-1]<=cap)
 ck("hidden_tree_path_maximum",max(vals)==cap)
N3=Matrix([[1,-1,0],[-1,2,-1],[0,-1,1]])
ck("hidden_exact_neumann",sorted(N3.eigenvals())==[0,1,3])

# Direct Grassmann coefficient test of the negative-exponent hidden Schur.
import itertools as it
from sympy import sqrt
def wedge(a,b,d):
 c={}
 for u,v in a.items():
  for w,x in b.items():
   if not u&w:
    par=sum((w&((1<<i)-1)).bit_count() for i in range(d) if (u>>i)&1)
    c[u|w]=c.get(u|w,0)+(-1)**par*v*x
 return c
def expform(A):
 d=A.rows
 lin={(1<<i)|(1<<j):A[i,j] for i,j in it.combinations(range(d),2) if A[i,j]!=0}
 acc=ans={0:1}
 for k in range(1,d//2+1):
  acc={u:expand(v/k) for u,v in wedge(acc,lin,d).items()}
  ans={u:expand(ans.get(u,0)+acc.get(u,0)) for u in set(ans)|set(acc)}
 return ans
def base(a,b,c,d,e,f):
 return Matrix([[0,a,b,c],[-a,0,d,e],[-b,-d,0,f],[-c,-e,-f,0]])

Fh=Matrix([[2,1,0,-1],[0,3,5,2]])
Fk=Matrix([[3,1],[2,-2]])
Cross=Matrix([[1,2],[0,-1],[2,3],[1,0]])
Ak=Matrix([[0,-2],[2,0]])
for k in range(1,6):
 Ah=base(1,k,3,-2,5,11)
 if Ah.det()==0: continue
 ext=(-Ak).row_join(-Fk.T).col_join(Fk.row_join(zeros(2)))
 forc=Cross.T.col_join(Fh)
 whole=(-Ah).row_join(-forc.T).col_join(forc.row_join(ext))
 expo=expform(whole)
 reduced=expform(ext-forc*Ah.inv()*forc.T)
 # hidden Pfaffian untouched; no inverse of the retained kernel.
 pf=expform(-Ah)[15]
 for tag in range(16):
  ch=expo.get((tag<<4)|15,0)
  ck("hidden_negative_exponent_exact_Schur",expand(ch-pf*reduced.get(tag,0))==0)
print(counts,"total",sum(counts.values()))
