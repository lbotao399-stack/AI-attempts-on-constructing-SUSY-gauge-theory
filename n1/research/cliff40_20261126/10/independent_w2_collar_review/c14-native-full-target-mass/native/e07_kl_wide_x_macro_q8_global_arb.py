from e07_kl_wide_x_macro_q8_reverse_sparse import *
from flint import acb_mat,arb,acb,ctx
from time import monotonic
ctx.prec=192;ctx.threads=1
def arb_end(s):
 p,m,e,_=s; return arb((int(-m if p else m),int(e)))
def cvv(v):
 if isinstance(v,(int,float)):return arb(v)
 a,b=map(arb_end,v._mpi_);z=arb((a+b)/2,(b-a)/2);assert z.lower()<=a and b<=z.upper();return z
def cv(v):
 return acb(cvv(v.real),cvv(v.imag))
def iv_end(a):
 m,e=a.man_exp();m,e=int(m),int(e)
 if m==0:return (0,0,0,0)
 return (int(m<0),abs(m),e,abs(m).bit_length())
def out(a):return [iv_end(a.lower()),iv_end(a.upper())]
def block(A,ii,jj):
 return acb_mat(len(ii),len(jj),[A[i,j]for i in ii for j in jj])
def bt(B,C):
 assert B.nrows()==C.nrows()
 return acb_mat(B.nrows(),B.ncols()+C.ncols(),[v for i in range(B.nrows())for A in (B,C)for v in [A[i,j]for j in range(A.ncols())]])
def eye(n):
 return acb_mat(n,n,[int(i==j)for i in range(n)for j in range(n)])
def pf(K):
 d=K.det()
 assert d.imag.contains(0) and d.real.lower()>0
 return d.real.sqrt()
def switch(m):
 if m==0:return
 k={1:'e07_kl_wide_x_m8_fourier.json',-1:'e07_kl_wide_x_minus8_fourier.json',2:'e07_kl_wide_x_plus2e8_fourier.json'}[m]
 # Recompute the pinned full GF list using actual directed mass Fourier;
 # the source, gamma signs and source/endpoint geometry are unchanged.
 import e07_kl_wide_x_macro_q8_lib as L
 L.G=[tuple(read(z)for z in v)for v in json.loads(Path(k).read_text())['values']]
 vals={(a,b):L.gf(a,b)for a,b in L.GF}
 L.GF.clear(); L.GF.update(vals)
def nz(v):
 a=abs(v);return getattr(a,"b",a)>0
def factors(h,ro,ci):
 L=acb_mat(len(ci),len(h));R=acb_mat(len(h),len(ro))
 for j,(src,dst,ls,rs) in enumerate(h):
  for si,ci0,v in ls:
   if nz(v):L[ci[src,si,ci0],j]+=cv(v)
  for si,ci0,v in rs:
   if nz(v):R[j,ro[dst,si,ci0]]+=cv(v)
 return L,R
def make_arb(U):
 U=dict(U)|{r:I,Q:I}
 C0=Src(dict(U)|{r:(0,0,0,0)});C=[C0]
 for k in range(4):
  C1=Src(dict(U)|{r:tuple(int(i==k)for i in range(4))})
  C.append({v:C1.get(v,0)-C0.get(v,0)for v in C1.keys()|C0.keys()})
 Pq,Pr=plist(Q),plist(r);Qn,Rn=len(Pq),len(Pr)
 h=halves_of(U,(p,q,x))
 B0=root_source(U)
 br=[(orig,s,c)for s in range(4)for c in range(3)]
 def unique(seq):return list(dict.fromkeys(seq))
 OO=unique(Pq+Pr+[a for zz in C for a,j in zz if nz(zz[a,j])]+[(dst,s,c)for _,dst,_,rs in h for s,c,v in rs])
 II=unique(Pq+Pr+br+[(src,s,c)for src,_,ls,_ in h for s,c,v in ls])
 oo={v:i for i,v in enumerate(OO)};ii={v:i for i,v in enumerate(II)}
 assert OO[:48]==II[:48]==Pq+Pr
 Fc={}
 def ff(a,sa,b,sb):
  k=(a,sa,b,sb)
  if k not in Fc:Fc[k]=cv(GF[a,b][sa][sb])
  return Fc[k]
 Fm=acb_mat(len(OO),len(II),[ff(a,s,b,t)if c==d else 0 for a,s,c in OO for b,t,d in II])
 L,R=factors(h,oo,ii)
 FL=Fm*L; RF=R*Fm; K=eye(len(h))+R*FL
 D=Fm-FL*K.solve(RF); P0=pf(K)
 B=acb_mat(len(II),4)
 for y,a in zip(B0,br):
  for j,b in enumerate(y):B[ii[a],j]=cv(b)
 V=D*B
 Cmat=acb_mat(20,len(OO))
 for k,z in enumerate(C):
  for (a,j),v in z.items():
   if nz(v):Cmat[4*k+j,oo[a]]+=cv(v)
 Cg=Cmat*D; cgv=Cmat*V
 qi={v:i for i,v in enumerate(Pq)};ri={v:i for i,v in enumerate(Pr)}
 jj=list(range(24));rr=list(range(24,48));src=list(range(20));j4=list(range(4))
 Qq,Qr,Rq0,Rr0=(block(D,a,b)for a,b in ((jj,jj),(jj,rr),(rr,jj),(rr,rr)))
 Yq,Yr=block(V,jj,j4),block(V,rr,j4);Cq,Cr=block(Cg,src,jj),block(Cg,src,rr)
 g0=acb_mat(5,1,[sum(cgv[k*4+j,j]for j in range(4))for k in range(5)])
 r_cache={}
 def bind(qv):
  Lq,Rq=factors(halves_of({Q:qv},(Q,)),qi,qi)
  Kq=eye(8)+Rq*Qq*Lq; Z=Kq.solve(Rq*bt(Qr,Yq)); 
  Z0=block(Z,list(range(8)),list(range(24))); ZX=block(Z,list(range(8)),list(range(24,28)))
  p0=P0*pf(Kq)
  Prq=Rq0*Lq;Pcq=Cq*Lq
  gr=Rr0-Prq*Z0; yr=Yr-Prq*ZX; cr=Cr-Pcq*Z0; cg=Pcq*ZX
  c0=g0-acb_mat(5,1,[sum(cg[4*k+j,j]for j in range(4))for k in range(5)])
  def at(rv):
   key=id(rv)
   if key not in r_cache:
    r_cache[key]=(rv,*factors(halves_of({r:rv},(r,)),ri,ri),[acb(1),*(cv(x)for x in rv)])
   rr0,Lr,Rr,a=r_cache[key]
   assert rr0 is rv
   T=eye(8)+Rr*gr*Lr; Z=T.solve(Rr*yr); P=p0*pf(T)
   cr0=acb_mat(4,24,[sum(a[k]*cr[k*4+j,i]for k in range(5))for j in range(4)for i in range(24)])
   tmp=cr0*Lr*Z
   N=sum(a[k]*c0[k,0]for k in range(5))-sum(tmp[j,j]for j in range(4))
   assert N.imag.contains(0)
   return P*N.real,P
  return at
 return bind
