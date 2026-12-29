#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
source=Path(__file__).with_name('check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py').read_bytes()
assert sha256(source).hexdigest()=='5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8'
exec(source.decode())
primary_U1new=U1new; primary_RU=RU
# Uses previously computed Wbase/U1 but constructs U1 via first-product and marked associator route.
# General normalized two-mark h_common coefficient: loop -, aux -, lambda=-p/2 derivative parity,
# external factor (-1)^|D| from primary common-root equation.
def hnorm(A,D):
 out=defaultdict(F)
 for (ae,ao),v in A.items():
  for (de,do),w in D.items():
   pairs=[]
   for i,a in enumerate(ao):
    for j,d0 in enumerate(de):
     if a[2]==d0[2]:pairs.append((a,d0,ae,ao[:i]+ao[i+1:],de[:j]+de[j+1:],do,(-1)**i))
   for i,a in enumerate(ae):
    for j,d0 in enumerate(do):
     if a[2]==d0[2]:pairs.append((a,d0,ae[:i]+ae[i+1:],ao,de,do[:j]+do[j+1:],(-1)**(len(ao)+j)))
   for a,d0,eA,oA,eD,oD,sg in pairs:
    extra=(-1)**(sumA(a[:2])+sumA(d0[:2])) # primary eq-A-28 parity cancels external common-root factor
    for AA,AD,k in splall(a[:2]):
     for DA,DD,l in splall(d0[:2]):
      m=simp(sumA(AA)+sumA(DA),sumA(AD)+sumA(DD))
      z=extra*(-1)**(sumA(AD)+sumA(DA))*sg*k*l*m*v*w
      for i,j,zz in [(x,y,1),(y,x,-1)]:
       pa=dA(mono(eA,oA),plus(plus(AA,DA),i))
       pd=dA(mono(eD,oD),plus(plus(AD,DD),j))
       for key,c in mul(pa,pd).items():out[key]+=z*zz*c
 return clean(out)
def hassoc(D):return add(sc(mul(hnorm(S,D),S),2),hnorm(D,mul(S,S)))
assert hassoc(Y0)==sc(add(sc(mul(htriangle(S,Y0),S),2),htriangle(Y0,mul(S,S))),-1)
# K(t) primitive of S⋆C, with K0=P (δP=SC).
K0=P
K1rhs=add(m1pure(S,C),sc(qfast(K0),-1))
assert not delta(K1rhs)
V=invbasis(0,2,6);assert len(V)==1
K1=lift(K1rhs) if False else None
# generic exact small δ preimage
def dpre(V,R):
 piv,_=rp([delta(w) for w in V]);u={}
 while R:
  k=min(R);v=R[k];assert k in piv
  w,z=piv[k];R=add(R,sc(w,-v));u=add(u,sc(z,v))
 return add(*(sc(V[j],v)for j,v in u.items()))
K1=dpre(V,K1rhs);assert delta(K1)==K1rhs
assert Y1==add(m1pure(S,B),sc(K0,2))
print('K1 size',len(K1),flush=True)
# V(t)=S⋆K−Z⋆C−H(S,S,C), closed if compatible general A∞ associator relation.
V0=add(mul(S,K0),sc(mul(Z,C),-1));assert not delta(V0)
V1=add(mul(S,K1),m1pure(S,K0),sc(m1pure(Z,C),-1),sc(hassoc(C),-1))
assert not add(delta(V1),qfast(V0))
R=invbasis(1,3,6);Vprim0=dpre(R,V0)
# adjust by δ cycles to solve second residual for V primitive.
r1=add(V1,sc(qfast(Vprim0),-1));assert not delta(r1)
piv,nn=rp([delta(w) for w in R]);cycles=[add(*(sc(R[j],z) for j,z in u.items()))for u in nn]
R0=invbasis(0,3,8);cols=[delta(v) for v in R0]+[qfast(w) for w in cycles];piv,nn=rp(cols)
def coords(B):
 u={};B=dict(B)
 while B:
  k=min(B);v=B[k];assert k in piv
  w,z=piv[k];B=add(B,sc(w,-v));u=add(u,sc(z,v))
 return u
co=coords(r1)
Vprim1=add(*(sc(R0[j],v) for j,v in co.items() if j<len(R0)))
adj=add(*(sc(cycles[j-len(R0)],v) for j,v in co.items() if j>=len(R0)))
Vprim0=add(Vprim0,adj)
assert not add(V1,sc(delta(Vprim1),-1),sc(qfast(Vprim0),-1))
# U=Z⋆B+H(S,S,B)+2t Vprim, exact by general A∞ identities. Leading U1 from first-order only.
U1h=add(m1pure(Z,B),hassoc(B),sc(Vprim0,2))
# compare to required first-order U equation directly:
assert delta(U1h)==add(mul(S,Y1),m1pure(S,Y0),sc(qfast(U0),-1))
Wh=add(mul(S,U1h),sc(mul(Z,Y1),-1),m1pure(S,U0),sc(m1pure(Z,Y0),-1),sc(hassoc(Y0),-1))
assert not delta(Wh)
Xaxis=mono(e=((0,0,0),),o=((1,0,0),(0,1,0),(2,0,0),(1,1,0),(0,2,0)))
xkey=next(iter(Xaxis));ratio=cartan(Wh).get(xkey,0)/Xaxis[xkey]
print('V0,V1,Vprim0,adj,Vprim1,U1h sizes',*[len(w)for w in (V0,V1,Vprim0,adj,Vprim1,U1h)],flush=True)
print('first-homotopy-only W axis ratio',ratio,flush=True)

assert ratio==F(15,4)
# Independent existing primary m2 benchmark is used ONLY to verify the first-homotopy route below.
# Full U2h solvability with literal m2, no assumption of unproved unclosed identity.
RUh=add(primary_RU,sc(qfast(add(U1h,sc(U1,-1))),-1))
U2h=dpre(invbasis(0,3,8),RUh)
assert delta(U2h)==RUh
assert not qfast(U2h)
# Full leading W from alternative route agrees exactly modulo delta with previously computed primary W.
assert not delta(add(Wh,sc(W,-1)))
assert delta(dpre(invbasis(1,4,8),add(Wh,sc(W,-1))))==add(Wh,sc(W,-1))
print('PASS alternative first-homotopy U1 verified against primary m2 full U2; W1 classes equal 15/4 X0',flush=True)
