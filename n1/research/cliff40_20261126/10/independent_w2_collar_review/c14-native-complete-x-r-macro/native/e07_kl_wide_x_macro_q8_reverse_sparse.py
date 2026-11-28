from e07_kl_wide_x_macro_q8_precontract import *
from collections import defaultdict
def Src(U):
 C=defaultdict(int)
 for y in active:
  zz=nbr(y,0); l=curv(U,y); rr=curv(U,zz)
  for pl in l.keys()|rr.keys():
   u=l.get(pl,[0]*3);v=rr.get(pl,[0]*3); d0=PLANES.index(pl)
   for c in range(3):
    for a in range(4):
     for b in range(4):
      if BI[d0,a,b]:
       z0=v[c]-u[c]
       c0=f('0.5' if y[0]==3 else '-0.5')*z0*g0[a]*g0[b]*z(BI[d0,a,b])
       if c0:
        C[((zz,b,c),a)]+=c0; C[((y,b,c),a)]-=c0
 return {k:v for k,v in C.items() if v}
def plist(e):
 return [(a,s,c)for a in (e[0],nbr(*e))for s in range(4)for c in range(3)]
def mul(A,B):
 return [[sum(u*v for u,v in zip(x,y))for y in zip(*B)]for x in A]
def plus(A,B,fac=-1):
 return [[x+fac*y for x,y in zip(a,b)] for a,b in zip(A,B)]
def factor(e,U,d):
 h=halves_of({e:U},(e,));assert len(h)==8
 W=[[(d[src,s,c],v)for s,c,v in L if v]for src,_,L,_ in h]
 X=[[(d[dst,s,c],v)for s,c,v in R if v]for _,dst,_,R in h]
 return W,X
def Rmul(R,A):
 n=len(A[0])
 return [[sum(v*A[k][j]for k,v in row)for j in range(n)]for row in R]
def Lmul(A,L):
 return [[sum(v*row[k]for k,v in col)for col in L]for row in A]
def pre_reverse(U):
 U=dict(U);U[r]=I;U[Q]=I
 h0=halves_of(U,(p,q,x));n=len(h0);assert n==24
 B=root_source(U)
 K=[[int(i==j)+km(l,h)for j,h in enumerate(h0)]for i,l in enumerate(h0)]
 Y,Pf0=lu(K,[[rhs(h,B,k)for k in range(4)]+[int(i==j)for j in range(n)]for i,h in enumerate(h0)])
 Z=[v[:4]for v in Y]; KI=[v[4:]for v in Y]
 @lru_cache(None)
 def left(a):
  ae,s,c=a
  return [sum(GF[ae,src][s][si]*v for si,j,v in L if j==c) for src,_,L,_ in h0]
 @lru_cache(None)
 def right(a):
  ae,s,c=a
  V=[sum(GF[dst,ae][si][s]*v for si,j,v in R if j==c)for _,dst,_,R in h0]
  return [sum(u*v for u,v in zip(k,V))for k in KI]
 @lru_cache(None)
 def g(a,b):
  ae,sa,ca=a;be,sb,cb=b
  return int(ca==cb)*GF[ae,be][sa][sb]-sum(u*v for u,v in zip(left(a),right(b)))
 @lru_cache(None)
 def gb(a,j):
  ae,s,c=a
  return sum(GF[ae,orig][s][b]*B[b*3+c][j]for b in range(4))-sum(u*V[j]for u,V in zip(left(a),Z))
 qu=plist(Q);rr=plist(r);qi={v:i for i,v in enumerate(qu)};ri={v:i for i,v in enumerate(rr)}
 Grr=[[g(a,b)for b in rr]for a in rr];Grq=[[g(a,b)for b in qu]for a in rr]
 Gqr=[[g(a,b)for b in rr]for a in qu];Gqq=[[g(a,b)for b in qu]for a in qu]
 Yr=[[gb(a,j)for j in range(4)]for a in rr]; Yq=[[gb(a,j)for j in range(4)]for a in qu]
 C0=Src(dict(U)|{r:(0,0,0,0)})
 Cs=[C0]
 for k in range(4):
  Ck=Src(dict(U)|{r:tuple(int(i==k)for i in range(4))})
  Cs.append({v:Ck.get(v,0)-C0.get(v,0)for v in Ck.keys()|C0.keys() if Ck.get(v,0)-C0.get(v,0)})
 # Row order gamma index j of the physical observed trace; conjugation
 # already in original BIVECTOR and gamma0 coefficients, not added here.
 g0c=[sum(c*gb(a,j)for (a,j),c in cc.items())for cc in Cs]
 def Cport(P):
  return [[sum(c*g(a,b)for (a,k),c in cc.items()if k==j)for b in P]for cc in Cs for j in range(4)]
 Cr=Cport(rr);Cq=Cport(qu)
 def bind(Qfield):
  Lq,Rq=factor(Q,Qfield,qi)
  Kq=Lmul(Rmul(Rq,Gqq),Lq)
  for i in range(8):Kq[i][i]+=1
  Vq=Rmul(Rq,Gqr);Xq=Rmul(Rq,Yq)
  Zq,pfq=lu(Kq,[a+b for a,b in zip(Vq,Xq)])
  Vq=[a[:24]for a in Zq]; Xq=[a[24:]for a in Zq]
  Prq=Lmul(Grq,Lq);Poq=Lmul(Cq,Lq)
  Brr=plus(Grr,mul(Prq,Vq));Byr=plus(Yr,mul(Prq,Xq))
  Bcr=plus(Cr,mul(Poq,Vq))
  c=[g0c[k]-sum(a*b for j in range(4)for a,b in zip(Poq[k*4+j],(Xq[u][j]for u in range(8))))for k in range(5)]
  def atom(Rfield):
   Lr,Rr=factor(r,Rfield,ri)
   Kr=Lmul(Rmul(Rr,Brr),Lr)
   for i in range(8):Kr[i][i]+=1
   Zr,pfr=lu(Kr,Rmul(Rr,Byr))
   C=[[sum(v*Bcr[i*4+j][k]for i,v in enumerate((1,*Rfield)))for k in range(24)]for j in range(4)]
   W=Lmul(C,Lr)
   N=sum(t*v for t,v in zip(c,(1,*Rfield)))-sum(u*Zr[k][j]for j in range(4)for k,u in enumerate(W[j]))
   assert N.imag.a<=0<=N.imag.b
   pf=Pf0*pfq*pfr
   return pf*N.real,pf
  return atom
 return bind
