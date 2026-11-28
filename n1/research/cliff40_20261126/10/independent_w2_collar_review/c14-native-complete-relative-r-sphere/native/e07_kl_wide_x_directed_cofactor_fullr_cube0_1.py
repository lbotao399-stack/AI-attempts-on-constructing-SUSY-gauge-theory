from pathlib import Path
from functools import lru_cache
import sys,itertools,json
from fractions import Fraction as F
from mpmath import iv
iv.dps=37
sys.path.insert(0,str(Path(__file__).resolve().parent/'solver'))
from ward_sample import GAMMA as GA,BIVECTOR as BI,PROJECTORS as PR
from wilson_gauge import PLANES
def f(a):
 a=F(a);return iv.mpf(a.numerator)/a.denominator
def z(a):return iv.mpc(float(a.real),float(a.imag))
def read(a):return iv.make_mpf(tuple(tuple(v)for v in a))
ft=json.loads(Path('e07_kl_wide_x_directed_fourier.json').read_text())
G=[tuple(read(a)for a in v)for v in ft['values']]
def nbr(x,d,s=1):return x[:d]+((x[d]+s)%6,)+x[d+1:]
def gf(a,b):
 dd=[y-x for y,x in zip(a,b)];phase=(-1 if dd[0]<0 else 1)
 n=0
 for v in dd:n=n*6+v%6
 g=G[n]
 return [[phase*(int(i==j)*g[0]+sum(z(GA[mu,i,j])*g[mu+1] for mu in range(4)if GA[mu,i,j]))for j in range(4)]for i in range(4)]
orig=(0,0,0,0); p=((0,1,0,0),2); r=((3,1,0,0),2); q=((5,0,0,0),0); x=((4,3,2,2),3)
eds=(p,r,q,x)
def qm(a,b):
 a0,x,y,z=a;b0,u,v,w=b
 return (a0*b0-x*u-y*v-z*w,a0*u+b0*x+y*w-z*v,a0*v+b0*y+z*u-x*w,a0*w+b0*z+x*v-y*u)
I=(1,0,0,0)
def neg(a):return (a[0],-a[1],-a[2],-a[3])
def cay(t,k):
 t=f(t);return tuple((1-t*t)/(1+t*t) if i==0 else 2*t/(1+t*t) if i==k else 0 for i in range(4))
def rot(a):
 h,u,v,w=a;l=a[1:];cross=((0,-w,v),(w,0,-u),(-v,u,0))
 return [[(2*h*h-1)*int(i==j)+2*l[i]*l[j]+2*h*cross[i][j] for j in range(3)]for i in range(3)]
# Enumerate only original clover leaves that read one of the four native links.
def words(y,n):
 for mu,nu in PLANES:
  steps=[(mu,1),(nu,1),(mu,-1),(nu,-1)]
  for k in range(4):
   v=y;W=[]
   for d,t in steps[k:]+steps[:k]:
    if t<0:v=nbr(v,d,-1)
    if (v,d)in eds:W.append(((v,d),t))
    if t>0:v=nbr(v,d)
   if W:yield n,(mu,nu),W
ls={y:list(words(y,0))for y in itertools.product(range(6),repeat=4) if y[0] in (2,3,4) or y==orig}
active=[y for y in ls if y[0] in (2,3) and (ls[y] or ls[nbr(y,0)])]
ports={orig}| {v for y in active for v in (y,nbr(y,0))}|{a for y,d in eds for a in (y,nbr(y,d))}
pends={orig}|{a for y,d in eds for a in (y,nbr(y,d))}
GF={(a,b):gf(a,b) for a in ports for b in pends}
def curv(U,y):
 d={}
 for _,pl,word in ls[y]:
  aa=I
  for a,t in word:aa=qm(aa,U[a] if t>0 else neg(U[a]))
  v=d.setdefault(pl,[0,0,0])
  for i in range(3):v[i]+=aa[i+1]/2
 return d
g0=[1,1,-1,-1]
def eval_atom(U):
 halves=[]
 for ed in eds:
  y,d=ed;w=nbr(y,d);uu=U[ed]
  M=rot(uu)
  for sign,src,dst in ((0,y,w),(1,w,y)):
   S=PR[2*d+sign]
   rows=(2,3) if d==0 and sign==0 else (0,1)
   rv=uu[1:]
   k=max(range(3),key=lambda i:float(abs(rv[i]).b)if hasattr(rv[i],'b')else abs(rv[i]))
   assert abs(rv[k]).a>0
   orient=1 if d==0 and y[0]==5 else -1
   for a in rows:
    for j in (i for i in range(3)if i!=k):
     L=[(b,c,orient*z(S[b,a])*(M[c][j] if sign==0 else M[j][c])-orient*z(S[b,a])*int(c==j)) for b in range(4)if S[b,a] for c in range(3)]
     R=[(b,c,z(S[a,b]/S[a,a])*u)for b in range(4)if S[a,b] for c,u in ((j,1),(k,-rv[j]/rv[k])) if not isinstance(u,int)or u]
     halves.append((src,dst,L,R))
 B=[[sum(v[c]*z(BI[PLANES.index(pl),j,l])for pl,v in curv(U,orig).items()if pl in PLANES[3:] and BI[PLANES.index(pl),j,l])for l in range(4)]for j in range(4)for c in range(3)]
 K=iv.matrix([[int(i==j)+sum(Rv*Lv*GF[(dst,src2)][a][b]for a,c,Rv in R for b,e,Lv in L2 if c==e)for j,(src2,_,L2,_) in enumerate(halves)]for i,(_,dst,_,R) in enumerate(halves)])
 rhs=[[sum(v*GF[(dst,orig)][a][b]*B[b*3+c][j]for a,c,v in R for b in range(4))for j in range(4)]for _,dst,_,R in halves]
 n=len(halves);assert n==32
 # Interval Gaussian elimination (no floating pivot choice required;
 # near-identity diagonal intervals never meet zero).
 A=[[K[i,j]for j in range(n)]+rhs[i]for i in range(n)]
 det=iv.mpc(1)
 for i in range(n):
  z0=A[i][i];assert abs(z0).a>0;det*=z0
  for j in range(i+1,n):
   v=A[j][i]/z0
   for k in range(i+1,n+4):A[j][k]-=v*A[i][k]
 Y=[[iv.mpc(0)for _ in range(4)]for _ in range(n)]
 for i in reversed(range(n)):
  for j in range(4):Y[i][j]=(A[i][n+j]-sum(A[i][k]*Y[k][j]for k in range(i+1,n)))/A[i][i]
 assert det.imag.a<=0<=det.imag.b and det.real.a>0
 pf=iv.sqrt(det.real)
 @lru_cache(None)
 def gs(a,spin,col,j):
  h=sum(GF[(a,orig)][spin][b]*B[b*3+col][j]for b in range(4))
  return h-sum(sum(GF[(a,src)][spin][b]*v for b,c,v in L if c==col)*Y[k][j]for k,(src,_,L,_) in enumerate(halves))
 g=iv.mpc(0)
 for y in active:
  zz=nbr(y,0); l=curv(U,y); rr=curv(U,zz)
  for pl in l.keys()|rr.keys():
   u=l.get(pl,[0]*3);v=rr.get(pl,[0]*3);d0=PLANES.index(pl)
   for c in range(3):
    z0=v[c]-u[c]
    if not hasattr(z0,'a') and not z0:continue
    for a in range(4):
     for b in range(4):
      if BI[d0,a,b]:
       g+=f('0.5' if y[0]==3 else '-0.5')*z0*g0[a]*g0[b]*z(BI[d0,a,b])*(gs(zz,b,c,a)-gs(y,b,c,a))
 assert g.imag.a<=0<=g.imag.b
 return pf*g.real
rd=json.loads(Path('e07_kl_wide_x_directed_radial.json').read_text())
phi=(1+iv.sqrt(5))/2
den=iv.sqrt(1+phi*phi)
ang=[(0,a,b*phi)for a in (-1,1)for b in (-1,1)]+[(b*phi,0,a)for a in (-1,1)for b in (-1,1)]+[(a,b*phi,0)for a in (-1,1)for b in (-1,1)]
D_p=json.loads(Path('e07_kl_wide_x_p_gaussian_one_node.json').read_text())
pv=(read(D_p['p_cos']),read(D_p['p_sin']),0,0)
A=[]
for t,w in zip(rd['nodes'],rd['weights']):
 a=f(t);ww=read(w)/12
 for v in ang:
  U={p:pv,q:cay('.00000025',3),x:(a,*(iv.sqrt(1-a*a)*u/den for u in v))}
  rs=read(json.loads(Path('e07_kl_wide_x_complete_r_radial_rule.json').read_text())['nodes'][1]); Rc=1-iv.mpf('2e-6')*rs; Rs=iv.sqrt(1-Rc*Rc)
  rrot=Rs/iv.sqrt(3); U[r]=(Rc,rrot,-1*rrot,-1*rrot);v0=eval_atom(U)
  U[r]=neg(U[r]);v1=eval_atom(U)
  A.append((ww,v0,v1)); print(len(A),v0,v1,flush=True)
  if '--pilot' in sys.argv:sys.exit()
out=sum(w*(v0+v1)/2 for w,v0,v1 in A)
print('FROZEN native directed even integral',out,flush=True)
Path('e07_kl_wide_x_directed_cofactor_fullr_cube0_1.json').write_text(json.dumps(dict(scope='fixed authentic p-index 0 r-index 1, w fixed and m0, r-cube 0, exact p one-node only after color3-closed orbit; complete x',even=out._mpi_,nodes=[(w._mpi_,u._mpi_,v._mpi_)for w,u,v in A]))+'\n')
