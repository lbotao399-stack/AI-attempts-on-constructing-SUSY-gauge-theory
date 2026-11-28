from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from itertools import permutations, combinations_with_replacement
from math import comb,factorial
import json
Pbase=Path('fifth-spin2-mixed-qs-moment.py')
assert sha256(Pbase.read_bytes()).hexdigest()=='555f7d78bdaacd85707fd3908ff3da824db4e2245102ee4e1d811e70b4f23a31'
src_text=Pbase.read_text(); exec(compile(src_text[:src_text.index('G=[];sqrt35=')],str(Pbase),'exec'),globals())
# Joint q^2*s, q*s^2, q^2*w, q*w^2 with original literal 12-port blocks.
tags=['q2s','qs2','q2w','qw2']
def black(v):return tuple(-s if i==0 else s for i,s in enumerate(v))
def of(p,x):return diagmark(black(M(p,x)))
def adds(seq):
 a,b=seq[0]
 for c,d0 in seq[1:]:a,b=A((a,b),(c,d0))
 return a,b
def polar(dd):
 Sx=M(B(np.eye(12)*0.5),A(dd,tr(dd)))
 return [Sx,A(dd,Sx,-1)]
ALL60=rows(range(60));F4=rows(range(4));JJ=[rows(range(12*j,12*(j+1)))for j in (0,1,3)]
jcat=rows(sum((list(j)for j in JJ),[]));Jstd=B(np.eye(60)[:,jcat])
LOC=[rows(range(12*j,12*(j+1)))for j in range(3)]
def edge(q,slot,id):
 g=[zt]*5;g[slot]=delta(q);return polar(take(DB(g),JJ[id],JJ[id]))
DQ0=edge(q,0,0)
Q24=rad(0,ivf(24));Q40=rad(0,ivf(40))
def power(T,X,Rpow):
 assert Rpow%2==0 and int(X)==X
 k=Rpow//2
 return sum((-1)**j*comb(k,j)*rad(X+2*j,ivf(T))for j in range(k+1))/(Q24 if T==24 else Q40)
chi=(4*rad(2,ivf(40))/Q40-1)/3
# p_f = q0*r_y, p_e=-y0*r_q, p_c=-r_q*r_y.
desc=[(1,0,0,1,1),(0,1,1,0,-1),(0,1,0,1,-1)]
par=[(0,1),(1,0),(1,1)]
patterns=[]
for idx,(qn,pn) in enumerate(((2,1),(1,2))):
 for a in range(qn+1):
  for b in range(pn+1):
   qlabs=[0]*(qn-a)+[1]*a; plabs=[2]*(pn-b)+[3]*b
   # q adj source count includes literal qvec.
   mod=((a+1)%2,b%2)
   ofacs=[]
   for i,j in combinations_with_replacement(range(3),2):
    if tuple((par[i][k]+par[j][k])%2 for k in (0,1))!=mod:continue
    x0,r0,y0,s0,sg0=desc[i];x1,r1,y1,s1,sg1=desc[j]
    prefmult=sg0*sg1*(1 if i==j else 2)
    trueq=power(24,a+x0+x1,1+2*qn-a+r0+r1)
    truep=power(40,b+y0+y1,2*pn-b+s0+s1)
    span=q[0]**a*iv.sqrt(1-q[0]**2)**(1+2*qn-a)*ivf(F(9,16))**b*iv.sqrt(1-ivf(F(9,16))**2)**(2*pn-b)
    ofacs.append((i,j,ivf(prefmult)*trueq*truep*chi/span))
   patterns.append((idx,tuple(qlabs+plabs),ofacs))
assert len(patterns)==12 and sum(len(a)for _,_,a in patterns)==18
rt=iv.sqrt(I(30));c1=iv.sqrt((15-2*rt)/35);c2=iv.sqrt((15+2*rt)/35)
mu=[-c2,-c1,c1,c2];gww=[1/((1-a*a)*((140*a**3-60*a)/8)**2)for a in mu]
assert sum(gww).a<=1<=sum(gww).b
cases=[]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
for a,wa in zip(mu,gww):
 t=iv.sqrt(1-a*a);u=[[a,t,I(0)],[I(1),I(0),I(0)],[I(0),I(0),t]]
 s=[ivf(F(9,16)),iv.sqrt(1-ivf(F(9,16))**2)*a,iv.sqrt(1-ivf(F(9,16))**2)*t,I(0)]
 ws=[]
 for n,w,_ in H:
  vector=[]
  for j,lab,terms in patterns:
   v=sum(f*(dot(n,u[i])*dot(n,u[k])-dot(u[i],u[k])/3)for i,k,f in terms)
   vector.append(ivD(ivf(w*F(15,2))*wa*v))
  ws.append(vector)
 cases.append(([edge(s,1,1),edge(s,3,2)],ws))
def eval_set(Pn,GG,sr,B0,kin,support):
 # ky[i,j] maps link j slots to link i slots. Linked source slots only.
 ptr=[take(GG,F4,LOC[l])for l in support]
 dr=[M(k,take(sr,LOC[l],F4))for k,l in zip(kin,support)]
 yy=[[M(k,take(Keff,LOC[l],LOC[m]))for m in support]for k,l in zip(kin,support)]
 p1=[sc(slo(yy[i][i]),F(1,2))for i in range(4)]
 O1=[of(p,x)for p,x in zip(ptr,dr)]
 cache={}
 def pair(i,j):
  k=tuple(sorted((i,j)))
  if k not in cache:
   t=adds([M(ptr[i],M(yy[i][j],dr[j])),M(ptr[j],M(yy[j][i],dr[i]))])
   log2=sc(slo(M(yy[i][j],yy[j][i])),F(-1,2))
   cache[k]=(black(t),p1[i]*p1[j]+log2,log2)
  return cache[k]
 out=[]
 for idx,(i,j,k),ws in patterns:
  Oij,Pij,Lij=pair(i,j);Oik,Pik,Lik=pair(i,k);Ojk,Pjk,Ljk=pair(j,k)
  x3=adds([M(ptr[i1],M(yy[i1][j1],M(yy[j1][k1],dr[k1])))for i1,j1,k1 in permutations((i,j,k))])
  log3=sc(slo(M(yy[i][j],M(yy[j][k],yy[k][i])))+slo(M(yy[i][k],M(yy[k][j],yy[j][i]))),F(1,2))
  P3=p1[i]*p1[j]*p1[k]+p1[i]*Ljk+p1[j]*Lik+p1[k]*Lij+log3
  raw=of(B(np.eye(4)),x3)+p1[i]*of(B(np.eye(4)),Ojk)+p1[j]*of(B(np.eye(4)),Oik)+p1[k]*of(B(np.eye(4)),Oij)+Pij*O1[k]+Pik*O1[j]+Pjk*O1[i]+P3*B0
  rep=2 if i==j or j==k else 1
  out.append(sc(raw,F(1,rep)))
 return out
acc=[d((0,0))for _ in tags];count=0
for i,(r,dr,_) in enumerate(rr0):
 k=i//12+3;wr=ivD((weight(k)-weight(5-k))/12)
 Pn=scalecomb(P,pack(r[1:]));items=[scalecomb((F0[0][j],F0[1][j]),pack(q[1:]))for j in range(3)]
 fd=scalecomb(tuple(np.array([a[k]for a in items])for k in range(2)),pack(r[1:]))
 for j,(_,_,dh) in enumerate(H):
  count+=1;delta0=DB([zt,zt,dr,zt,dh]);f,pf,_,_=fact(A(idem(60),M(delta0,K)));pf=d(pf)
  Gs=f(Jstd);Keff=M(take(K,jcat,ALL60),Gs);Pe=M(Pn,Gs)
  X=f(M(delta0,src));sr=take(A(src,M(K,X),-1),jcat,F4);B0=diagmark(A(fd,M(Pn,X),-1))
  for other,ws in cases:
   for v,ds in enumerate(other):
    values=eval_set(Pn,Pe,sr,B0,DQ0+ds,[0,0,v+1,v+1])
    for k,(idx,_,_) in enumerate(patterns):
     acc[idx+2*v]=acc[idx+2*v]+wr*pf*ws[j][k]*values[k]
assert count==936
sm=sum(acc,d((0,0)))
print(json.dumps(dict(status='FOUR_ACTUAL_NATIVE_CUBIC_Q_S_W_PAIR_MOMENTS',original_native_r_h_shared_factors=count,
 exact_relative_gauss_nodes=4,signed_pair_sector_labels=tags,complete_spatial_k0_sector_exact=list(map(intv,acc)),
 complete_spatial_k0_sector_display=list(map(fl,acc)),signed_known_cubic_pair_sum_exact=intv(sm),signed_known_cubic_pair_sum_display=fl(sm),
 remaining_cubic=['s2w','sw2','qsw'],remaining_full_physical_tail=True)))
