#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
base=Path(__file__).with_name('check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py').read_bytes()
assert sha256(base).hexdigest()=='5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8'
exec(base.decode().split("M2fan=m2fanSY(Y0)")[0])
from itertools import permutations
@lru_cache(None)
def triplebbb(aa,bb,cc):
 terms=defaultdict(F)
 for d,e in product(colors,repeat=2):
  col=col2(aa[2],bb[2],cc[2],d,e)
  if not col:continue
  for AD,AE,k in splall(aa[:2]):
   for BD,BE,l in splall(bb[:2]):
    for CD,CE,m in splall(cc[:2]):
     z=moment(tuple(map(sumA,(AD,AE,BD,BE,CD,CE))))
     D=plus(plus(AD,BD),CD);E=plus(plus(AE,BE),CE)
     for j,sg in [(0,1),(1,-2),(2,1)]:
      DD=plus(D,(2-j,j))+(d,);EE=plus(E,(j,2-j))+(e,)
      a=-F(1,2)*col*k*l*m*z*sg
      for key,v in add(mono(e=(DD,),o=(EE,),c=a),mono(e=(EE,),o=(DD,),c=-a)).items():terms[key]+=v
 return clean(terms)
def Q2full(P):
 terms=defaultdict(F)
 for (ev,od),v in P.items():
  for a,b in permutations(range(len(ev)),2):
   ee=tuple(e for i,e in enumerate(ev) if i not in (a,b))
   for k,t in enumerate(od):
    for aa,bb,cc in permutations((ev[a],ev[b],t)):
     # q2 bbc counts ordered b pair ONCE, and all placements of c.
     # permutations contains two b orders already, so divide by 2.
     for (e,o),w in triple(aa,bb,cc).items():
      for key,z in mono(e=ee+e,o=o+od[:k]+od[k+1:],c=-v*w*(-1)**k/2).items():terms[key]+=z
  for a,b,c in permutations(range(len(ev)),3):
   ee=tuple(e for i,e in enumerate(ev) if i not in (a,b,c))
   for (e,o),w in triplebbb(ev[a],ev[b],ev[c]).items():
    for key,z in mono(e=ee+e,o=o+od,c=v*w).items():terms[key]+=z
 return clean(terms)
assert Q2full(Y0)==Q2bar(Y0)
def m2general(Bfield):
 T=defaultdict(F)
 for (ee,aa),v in S.items():
  assert not ee and len(aa)==2
  for i,j in [(0,1),(1,0)]:
   A,Av=aa[i],aa[j];sg=-1 if i<j else 1
   for (ev,od),w in Bfield.items():
    assert all(t[:2]==zero for t in ev)
    for bi,bj in permutations(range(len(ev)),2):
     B0,Bv=ev[bi],ev[bj]; e=tuple(t for k,t in enumerate(ev) if k not in (bi,bj))
     for x0,u0 in product(colors,repeat=2):
      co=eps(x0,A[2],B0[2])*eps(u0,Av[2],Bv[2])
      if not co:continue
      for AD,AE,k in splall(A[:2]):
       for VD,VE,l in splall(Av[:2]):
        wt=fan_weight
        for pol,powr in [(fa,sumA(AD)),(fb,sumA(AE)),(fc,sumA(VD)),(fd,sumA(VE))]:wt=pmul(wt,ppow(pol,powr))
        mom=integrate(wt,(1,3))
        for m,f in [(0,1),(1,-2),(2,1)]:
         for key,z in mono(e=e,o=(plus(plus(AD,VD),(2-m,m))+(x0,),plus(plus(AE,VE),(m,2-m))+(u0,))+od,c=-F(1,2)*sg*co*v*w*k*l*mom*f).items():T[key]+=z
 for (ee,aa),v in S.items():
  for i,A in enumerate(aa):
   remain=aa[1-i]
   for (ev,od),w in Bfield.items():
    for bi,bj in permutations(range(len(ev)),2):
     B0,Bv=ev[bi],ev[bj]; e=tuple(t for k,t in enumerate(ev) if k not in (bi,bj))
     for x0 in colors:
      co=sum(eps(x0,B0[2],r)*eps(r,A[2],Bv[2])for r in colors)
      if not co:continue
      for AX,AY,k in splall(A[:2]):
       mom=integrate(pmul(Bweight,pmul(ppow(ba,sumA(AX)),ppow(bb,sumA(AY)))))
       for m,f in [(0,1),(1,-2),(2,1)]:
        for key,z in mono(e=e,o=(plus(AX,(2-m,m))+(x0,),plus(plus(remain[:2],AY),(m,2-m))+(remain[2],))+od,c=-(-1)**i*co*v*w*k*mom*f).items():T[key]+=z
 return clean(T)
assert m2general(Y0)==add(sc(m2fanSY(Y0),-1),m2BSY(Y0))
def liftcols(v,cols):
 p,_=rp(cols);u={}
 while v:
  k=min(v);z=v[k];assert k in p,(k,len(v))
  w,a=p[k];v=add(v,sc(w,-z));u=add(u,sc(a,z))
 return u
def liftD(v,V):
 u=liftcols(v,[delta(x) for x in V])
 W=add(*(sc(V[i],c) for i,c in u.items()));assert delta(W)==v
 return W
A0=mul(B,Y0)
A1=liftD(sc(qfast(A0),-1),invbasis(3,2,4))
F2=Q2full(A0)
assert not add(delta(F2),qfast(qfast(A0)))
A2=liftD(sc(add(F2,qfast(A1)),-1),invbasis(2,2,6))
print('B²S A0 A1 A2',len(A0),len(A1),len(A2),flush=True)
assert not add(delta(A2),F2,qfast(A1))

# Primary n=3 fan, weight r1² r2 r3 r4 (1-r4) r6² and two-simplex r5,r6.
# f=-eps gives f^4=+eps^4, common g removed. All b:
# (-ig)^4=g^4, prefactor -1/(2C^3), output Θ(bD cE-cD bE): -1/2.
# With exactly one c: (-ig)^3 Θ/(ig)=+g²Θ, output -g² cD cE,
# prefactor negative gives +1/2 normalized cc.
def extend6(p):return {k+(0,0):v for k,v in p.items()}
o6={(0,)*6:1};v6=[{tuple(int(i==j) for i in range(6)):1} for j in range(6)]
r_1,r_2,r_3,r_4,r_5,r_6=v6
minus=lambda p:padd(o6,psc(p,-1))
Aprev=[minus(r_2),r_2]
Anew=[pmul(minus(r_4),a) for a in Aprev]+[r_4]
D6=[padd(minus(r_1) if i==0 else {},pmul(pmul(r_1,minus(r_3)),Aprev[i]) if i<2 else {},pmul(pmul(pmul(r_1,r_3),minus(r_5)),Anew[i])) for i in range(3)]+[pmul(pmul(r_1,r_3),r_5)]
E6=[pmul(r_6,a) for a in Anew]+[minus(r_6)]
assert padd(*D6)==o6 and padd(*E6)==o6
W6=pmul(pmul(pmul(pmul(pmul(r_1,r_1),r_2),r_3),pmul(r_4,minus(r_4))),pmul(r_6,r_6))
@lru_cache(None)
def moment3(k):
 p=W6
 for i in range(4):
  for j,P in enumerate((D6,E6)):
   for _ in range(k[2*i+j]):p=pmul(p,P[i])
 return sum(F(c*factorial(u)*factorial(v),(a+1)*(b+1)*(d+1)*(e+1)*factorial(u+v+2)) for (a,b,d,e,u,v),c in p.items())
# beta r1²=1/3,r2=1/2,r3=1/2,r4(1-r4)=1/6, simplex r6²=1/12.
assert moment3((0,)*8)==F(1,864)
@lru_cache(None)
def col3(A,B,C,Ff,D,E):
 return sum(eps(A,D,R)*eps(B,R,T)*eps(C,T,U)*eps(Ff,U,E) for R,T,U in product(colors,repeat=3))
@lru_cache(None)
def fan3(letters,mixed):
 terms=defaultdict(F)
 for d,e in product(colors,repeat=2):
  col=col3(*[a[2] for a in letters],d,e)
  if not col:continue
  for ss in product(*[list(splall(a[:2])) for a in letters]):
   D=zero;E=zero;k=1;kk=[]
   for AD,AE,j in ss:
    D=plus(D,AD);E=plus(E,AE);k*=j;kk.extend((sumA(AD),sumA(AE)))
   z=moment3(tuple(kk))
   for j in range(4):
    DD=plus(D,(3-j,j))+(d,);EE=plus(E,(j,3-j))+(e,)
    a=F(1,2)*col*k*z*comb(3,j)*(-1)**j
    W=mono(o=(DD,EE),c=a) if mixed else add(mono(e=(DD,),o=(EE,),c=-a),mono(e=(EE,),o=(DD,),c=a))
    for key,v in W.items():terms[key]+=v
 return clean(terms)
def Q3full(P):
 terms=defaultdict(F)
 for(ev,od),v in P.items():
  for bset in __import__('itertools').combinations(range(len(ev)),3):
   ee=tuple(t for i,t in enumerate(ev) if i not in bset)
   b=tuple(ev[i] for i in bset)
   for k,t in enumerate(od):
    for ls in permutations(b+(t,)):
     for(e,o),w in fan3(ls,True).items():
      for key,z in mono(e=ee+e,o=o+od[:k]+od[k+1:],c=v*w*(-1)**k).items():terms[key]+=z
  for bs in __import__('itertools').combinations(range(len(ev)),4):
   ee=tuple(t for i,t in enumerate(ev) if i not in bs)
   for ls in permutations(tuple(ev[i] for i in bs)):
    for(e,o),w in fan3(ls,False).items():
     for key,z in mono(e=ee+e,o=o+od,c=v*w).items():terms[key]+=z
 return clean(terms)
R3=add(Q3full(A0),Q2full(A1),qfast(A2))
# A separately derived sign is checked by exact third QME on A0.
assert not add(delta(Q3full(A0)),qfast(Q2full(A0)),Q2full(qfast(A0)))
assert not delta(R3)
V2=invbasis(2,2,6);p2,n2=rp([delta(v) for v in V2]);C2=[add(*(sc(V2[i],c) for i,c in u.items())) for u in n2]
V3=invbasis(1,2,8)
cols3=[delta(v) for v in V3]+[qfast(v) for v in C2]
u3=liftcols(sc(R3,-1),cols3)
A3=add(*(sc(V3[i],c) for i,c in u3.items() if i<len(V3)))
DeltaA2=add(*(sc(C2[i-len(V3)],c) for i,c in u3.items() if i>=len(V3)))
assert not delta(DeltaA2)
A2=add(A2,DeltaA2)
assert not add(delta(A3),Q3full(A0),Q2full(A1),qfast(A2))
print('third-QME PASS; A2 correction and A3 sizes',len(DeltaA2),len(A3),flush=True)
# Formal order4 obstruction belongs to h0,r3 and has zero δ cohom by exact N10 scalar table,
# so some A4 exists by full primary nilpotence. Its choice and higher h-inadmissible terms
# cannot affect the leading t² product class tested below.
QG=Q2full(mul(S,A0))
assert not add(delta(QG),qfast(qfast(mul(S,A0))))
M=m2general(A0)
need=add(mul(S,F2),m1pure(S,qfast(A0)),sc(QG,-1),sc(qfast(m1pure(S,A0)),-1))
assert delta(M)==need
print('binary full QME and Leibniz PASS',len(M),flush=True)
U0=mul(mul(B,B),Z);assert delta(U0)==mul(S,A0)
R1=add(mul(S,A1),m1pure(S,A0),sc(qfast(U0),-1))
assert not delta(R1)
# N12 h3 r3 primitive; h3,r4 H_delta=0 known
U1=liftD(R1,invbasis(3,3,6))
R2=add(mul(S,A2),m1pure(S,A1),M,sc(qfast(U1),-1),sc(Q2full(U0),-1))
assert not delta(R2)
print('S B²S U0 U1 R2',len(U0),len(U1),len(R2),flush=True)
P0=Pi(add(mul(B,mul(dA(S,(0,2)),dA(S,(2,0)))),sc(mul(dA(B,(0,2)),mul(S,dA(S,(2,0)))),2)),6)
assert not delta(P0)

J=dot(x,zero,True)
L3=[mul(B,mul(dA(J,(0,1)),dA(S,(1,1)))),mul(B,mul(dA(J,(0,2)),dA(S,(1,0)))),mul(dA(B,(0,1)),mul(J,dA(S,(1,1)))),mul(J,mul(dA(J,(0,1)),dA(J,(0,2))))]
L3=[Pi(v,6) for v in L3]
cols_cart=[cartan(qfast(v)) for v in L3]+[cartan(P0)]
assert rank(cols_cart)==5
u_cart=liftcols(cartan(R2),cols_cart)
print("Cartan first quotient coefficient",u_cart.get(4,0),flush=True)

# Known exact prior Hdelta and first rank imply the kernel has dimension5.
# Exact rank5 Cartan on the four incoming classes and P0 identifies R2
# using its exact delta closure and full formal product closure, not an
# assumed map Cartan→E2. Verify all polynomial reconstruction here.
assert add(*(sc(cols_cart[i],c) for i,c in u_cart.items()))==cartan(R2)
assert u_cart.get(4,0)==F(1,4)
print("PASS exact homogeneous formal S B²S module coefficient",flush=True)
