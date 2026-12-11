#!/usr/bin/env python3
"""Exact finite guards only for R150. No numerical interacting Wilson bound."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha1
from random import Random
import sys

root=Path(sys.argv[1]) if len(sys.argv)>1 else Path("r149_input/n1/research/november_d06_rotation_recovery_20261203")
pins={
 "actual_point_to_set_entropy.md":"1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4",
 "collective134.md":"97ad7d945335f44be0571344c4142ff9559f9e96",
 "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
 "actual_scalar_source_entropy.md":"ef917c7b875f30f4472b435d31505faea48424c1",
 "next149.md":"00387ed2dbe5fd2a07759c3ef2d610feb522d0b6",
}
for name,pin in pins.items():
 p=root/name
 if name=="next149.md" and not p.exists(): p=Path("r149_packet")/name
 data=p.read_bytes()
 assert sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==pin, name

rng=Random(150)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def norm2(a): return dot(a,a)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def matvec(A,v): return tuple(dot(r,v) for r in A)
def transpose(A): return list(zip(*A))
def quat_rotation(v):
 # rational stereographic unit quaternion followed by its adjoint
 s=norm2(v); d=1+s
 a=(1-s)/d; x,y,z=[2*c/d for c in v]
 assert a*a+x*x+y*y+z*z==1
 return [
 [1-2*(y*y+z*z),2*(x*y-a*z),2*(x*z+a*y)],
 [2*(x*y+a*z),1-2*(x*x+z*z),2*(y*z-a*x)],
 [2*(x*z-a*y),2*(y*z+a*x),1-2*(x*x+y*y)],
 ]
edges=0; global_count=0
for N in [2,3,4]:
 sites=list(product(range(N),repeat=4))
 for t in [F(0),F(1,7),F(1,2),F(6,7),F(1)]:
  psi={x:tuple(F(rng.randint(-5,5),rng.randint(1,4)) for _ in range(3)) for x in sites}
  B={x for x in sites if x[0]<N//2}
  rhs=F(0); lhs=4*sum(norm2(p) for p in psi.values())
  for x in sites:
   for j in range(4):
    y=list(x); y[j]=(y[j]+1)%N; y=tuple(y)
    A=quat_rotation(tuple(F(rng.randint(-3,3),rng.randint(1,5)) for _ in range(3)))
    # The genuine all-AP seam is a signed unitary transport.
    T=[[-c for c in r] for r in A] if x[j]==N-1 else A
    assert all(dot(a,b)==int(i==k) for i,a in enumerate(T) for k,b in enumerate(T))
    py=matvec(T,psi[y]); xnorm=norm2(psi[x]); ynorm=norm2(psi[y])
    assert norm2(py)==ynorm
    w=t if (x in B)!=(y in B) else F(1)
    c=dot(psi[x],py)
    eform=(w*norm2(sub(psi[x],py))+(1-w)*(xnorm+ynorm))/2
    assert eform==(xnorm+ynorm-2*w*c)/2>=0
    rhs+=eform; lhs-=w*c
    edges+=1
  assert lhs==rhs>=0
  global_count+=1

# Nearest-hop closed-word contact fixture (no analytic Wilson claim).
# Actual support argument needs only nearest-neighbor matrix blocks.
def matmul_sparse(A,B):
 C=[{} for _ in A]
 for i,row in enumerate(A):
  for k,a in row.items():
   for j,b in B[k].items(): C[i][j]=C[i].get(j,0)+a*b
 return C
def trace_powers(A,d):
 N=len(A); P=[{i:F(1)} for i in range(N)]; out=[]
 for _ in range(d+1):
  out.append(sum(P[i].get(i,0) for i in range(N)))
  P=matmul_sparse(P,A)
 return out
word_count=0
for _ in range(20):
 N=20; B=set(range(10)); degree=4
 A=[{i:F(rng.randint(2,5),3),(i+1)%N:F(rng.randint(1,5),7),(i-1)%N:F(-rng.randint(1,5),5)} for i in range(N)]
 cut=[{j:c for j,c in row.items() if (i in B)==(j in B)} for i,row in enumerate(A)]
 # Distance to nearest crossing endpoint = 4 at x=4 or 5.
 for x in [4,5,14,15]:
  v=F(2,3)
  A1=[dict(row) for row in A]; A1[x][x]+=v
  C1=[dict(row) for row in cut]; C1[x][x]+=v
  lhs=[x-y for x,y in zip(trace_powers(A1,degree),trace_powers(C1,degree))]
  rhs=[x-y for x,y in zip(trace_powers(A,degree),trace_powers(cut,degree))]
  assert lhs==rhs
  word_count+=degree+1

# Finite actual-density identities with a conditionally split reference.
def prob(n):
 vals=[F(rng.randint(1,19)) for _ in range(n)]
 total=sum(vals); return [x/total for x in vals]
renyi_count=0; cap_count=0; tail_count=0
for _ in range(250):
 nx,nz,ny=[rng.randint(2,4) for _ in range(3)]
 X=range(nx);Z=range(nz);Y=range(ny)
 pz=prob(nz); pxz=[prob(nx) for z in Z]; pyz=[prob(ny) for z in Z]
 haar=prob(nz)
 L=F(rng.randint(2,8))
 w={(x,z,y):F(rng.randint(1,L.numerator**2),L.numerator) for x,z,y in product(X,Z,Y)}
 raw={(x,z,y):pz[z]*pxz[z][x]*pyz[z][y]*w[x,z,y] for x,z,y in product(X,Z,Y)}
 total=sum(raw.values()); joint={k:v/total for k,v in raw.items()}
 pX={(x,z):sum(joint[x,z,y] for y in Y) for x,z in product(X,Z)}
 pY={y:sum(joint[x,z,y] for x,z in product(X,Z)) for y in Y}
 pZ={z:sum(pX[x,z] for x in X) for z in Z}
 pZY={(z,y):sum(joint[x,z,y] for x in X) for z,y in product(Z,Y)}
 lz=max(pZY[z,y]/pY[y]/haar[z] for z,y in product(Z,Y))
 S=L**4*lz # exp(S) in the paper
 r={(x,z,y):joint[x,z,y]/(pX[x,z]*pY[y]) for x,z,y in product(X,Z,Y)}
 for x,z,y in product(X,Z,Y):
  p_cond=joint[x,z,y]/pZY[z,y]
  p_marg=pX[x,z]/pZ[z]
  assert 1/L**2<=p_cond/pxz[z][x]<=L**2
  assert 1/L**2<=p_marg/pxz[z][x]<=L**2
  assert 1/L**4<=p_cond/p_marg<=L**4
  assert r[x,z,y] <= S*haar[z]/pZ[z]
  cap_count+=1
 assert sum(v*haar[z]/pZ[z] for (x,z,y),v in joint.items())==1
 RY={y:sum(pX[x,z]*r[x,z,y]**2 for x,z in product(X,Z)) for y in Y}
 e_R=sum(pY[y]*RY[y] for y in Y)
 joint_R=sum(joint[k]*r[k] for k in joint)
 assert e_R==joint_R<=S
 for z in Z:
  R_cond=sum(joint[x,z,y]/pZ[z]*(joint[x,z,y]/pZY[z,y])/(pX[x,z]/pZ[z]) for x,y in product(X,Y))
  assert R_cond<=L**4
  renyi_count+=1
 for T in [F(1),F(5,4),F(3,2),F(2),F(3)]:
  pbad=sum(pY[y] for y in Y if RY[y]>S*T)
  assert pbad<=1/T
  tail_count+=1
 # Hölder p=2 exact Cauchy square with positive signed profile exponent proxy.
 for y in Y:
  wH={(x,z):F(rng.randint(1,21),rng.randint(1,5)) for x,z in product(X,Z)}
  lhs=sum(joint[x,z,y]/pY[y]*wH[x,z] for x,z in product(X,Z))
  rhs=sum(pX[x,z]*wH[x,z]**2 for x,z in product(X,Z))*RY[y]
  assert lhs**2<=rhs
  renyi_count+=1

# Entropy directional optimizer and physical cut-price arithmetic.
opt_count=0
for B in [F(1,5),F(1),F(3),F(21)]:
 for tau in [F(1,7),F(1,2),F(1),F(2),F(17)]:
  S=B*tau*tau
  assert B*tau+S/tau==2*B*tau
  for j in range(1,10):
   t=tau*F(j,3)
   assert B*t+S/t>=2*B*tau
   opt_count+=1
price_count=0
for N in [16,64,256,1024]:
 for P in [1,int(N**0.5)]:
  a=F(P,N)
  for p in range(7,13):
   assert a**-6*F(1,N**p)<=F(1,N**(p-6))
   price_count+=1
pol_count=0
for A,B,C,l,n in product(range(-2,3),range(-3,4),range(-2,3),[F(1,3),F(2),F(5,2)],[1,4,9]):
 plus=A+2*l*B+l*l*C; minus=A-2*l*B+l*l*C
 assert plus-minus==4*l*B
 h=l*int(n**0.5)
 assert n*l*l==h*h and h*h+l*l*n==2*h*h
 pol_count+=1
print("polarization guards",pol_count)
print("pins",len(pins),"unitary weighted edges",edges,"global Wilson quadratic",global_count,
      "closed-word exact cut/profile",word_count,"conditional density guards",cap_count,
      "renyi/Cauchy guards",renyi_count,"tail guards",tail_count,
      "optimizer",opt_count,"physical price",price_count)
