from env import *
from scipy.optimize import minimize
from itertools import combinations_with_replacement
from functools import lru_cache
from ratio import enclosure,cp,cn,pf
from gram import pt,add as ia,neg
PIV0=PIV
def cm(x,y):return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def exact_K(q,R):
 w,x,y,z=q;v=[x,y,z];norm=sum(t*t for t in q)
 cross=[[0,-z,y],[z,0,-x],[-y,x,0]]
 Q=[[2*(v[i]*v[j]+w*cross[i][j]+(w*w if i==j else 0))-int(i==j)*norm for j in range(3)] for i in range(3)]
 M=[[F(0)]*12 for _ in range(12)]
 for h in range(2):
  for i,j in product(range(3),repeat=2):
   a=3*h+i;b=6+3*h+j;M[a][b]=norm*R[i][j]-Q[i][j];M[b][a]=-M[a][b]
 return M
def p4(A,B,sgn,L):
 s={}
 for v in vars:s=add(s,mul(v,v))
 den=add(const(1),s);d2=mul(den,den)
 v=[sc(add(const(1),sc(s,-1)),sgn)]+[sc(v,2) for v in vars]
 y=[mul(v[i],v[j]) for i,j in combinations_with_replacement(range(4),2)]
 pp=sc(mul(d2,d2),L)
 for i in range(len(y)):
  pp=add(pp,sc(mul(y[i],d2),-A[i]))
  for j in range(len(y)):pp=add(pp,sc(mul(y[i],y[j]),-B[i][j]))
 return pp
def bern8(p):
 # Per-coordinate separable exact conversion of sparse power polynomial z=2w−1.
 deg=8;a=dict(p)
 for j in range(3):
  b={}
  for xyz,c in a.items():
   for k in range(xyz[j]+1):
    t=xyz[:j]+(k,)+xyz[j+1:]
    b[t]=b.get(t,F(0))+c*comb(xyz[j],k)*2**k*(-1)**(xyz[j]-k)
  a=b
 for j in range(3):
  b={}
  for xyz,c in a.items():
   for k in range(xyz[j],deg+1):
    t=xyz[:j]+(k,)+xyz[j+1:]
    b[t]=b.get(t,F(0))+c*F(comb(k,xyz[j]),comb(deg,xyz[j]))
  a=b
 return {k:a.get(k,F(0)) for k in product(range(9),repeat=3)}
def half8(A,axis):
 left={};right={}
 for i,j in product(range(9),repeat=2):
  keys=[tuple((i,j)[:axis]+(k,)+(i,j)[axis:]) for k in range(9)]
  a=[A[k] for k in keys];l=[];r=[]
  while a:
   l.append(a[0]);r.append(a[-1]);a=[(x+y)/2 for x,y in zip(a,a[1:])]
  for k,x,y in zip(keys,l,r[::-1]):left[k]=x;right[k]=y
 return left,right
def check4(A,B,L,budget):
 work=[(bern8(p4(A,B,s,L)),0) for s in (1,-1)]; n=0;dx=0
 while work:
  if n>=budget:return False,n,dx
  p,d=work.pop();n+=1;dx=max(dx,d)
  if min(p.values())>=0:continue
  if max(p.values())<0 or d>=30:return False,n,dx
  work.extend((a,d+1) for a in half8(p,d%3))
 return True,n,dx
def main(p,raw):
 if hashlib.sha256(p).hexdigest()!=PIV or hashlib.sha256(raw).hexdigest()!=PIN:raise ValueError("not the frozen 810019 m0 pivot/raw")
 d=json.loads(p);z=d["compressed_complex_centers"];e=d["compressed_component_radii"]
 R=ad(tuple(F(float(t)) for t in np.frombuffer(raw,dtype="<f8").reshape(1296,4,4)[0,1]))
 Z=[[(F(z[i][j][0]),F(z[i][j][1])) if i!=j else (F(0),F(0)) for j in range(12)]for i in range(12)]
 ids=list(combinations_with_replacement(range(4),2))
 vec=[tuple(F(j==i) for j in range(4)) for i in range(4)]
 kk=[exact_K(x,R) for x in vec]; ks=[]
 for i,j in ids:
  if j==i:ks.append(kk[i]);continue
  k=exact_K(tuple(a+b for a,b in zip(vec[i],vec[j])),R)
  ks.append([[k[x][y]-kk[i][x][y]-kk[j][x][y] for y in range(12)]for x in range(12)])
 T=[[[tuple(sum(k[i][l]*Z[l][j][t] for l in range(12)) for t in (0,1)) for j in range(12)]for i in range(12)]for k in ks]
 A=[sum(t[i][i][0] for i in range(12))/2 for t in T]
 B=[[-sum(cm(u[i][j],v[j][i])[0] for i,j in product(range(12),repeat=2))/4 for v in T]for u in T]
 a0=np.array(A,float);b0=np.array(B,float)
 def score(q):
  q=q/np.linalg.norm(q);y=np.array([q[i]*q[j] for i,j in ids])
  return -float(np.einsum('i,i->',a0,y,optimize=False)+np.einsum('i,ij,j->',y,b0,y,optimize=False))
 opt=min((minimize(score,np.array(x,float),method="BFGS") for x in vec),key=lambda o:o.fun)
 vals=[]
 low=F(0); q=opt.x/np.linalg.norm(opt.x)
 zz=[F(round(float(v/(1+abs(q[0])))*100000),100000) for v in q[1:]]
 nn=sum(v*v for v in zz); QR=tuple([((1-nn)/(1+nn))*(1 if q[0]>=0 else -1)]+[2*v/(1+nn) for v in zz]);assert sum(v*v for v in QR)==1
 # Directed exact-anchor Pf lower, not optimizer's floating score.
 U=[[cp(0.) for _ in range(24)] for _ in range(24)]
 K=exact_K(QR,R)
 for i in range(12):
  U[i][i+12]=cp(1.);U[i+12][i]=cp(-1.)
  for j in range(i+1,12):
   a=tuple(ia(pt(z[i][j][t]),(-e[i][j],e[i][j])) for t in (0,1));U[i][j]=a;U[j][i]=cn(a)
  for j in range(12):U[i+12][j+12]=enclosure(K[i][j]),pt(0.)
 iv,_,_=pf(U); assert iv[0][0]>0 and iv[1][0]<=0<=iv[1][1]
 for L in [F(125,10000),F(124,10000),F(1236,100000),F(1235,100000),F(24699,2000000)]:
  ok,n,dep=check4(A,B,L,350);vals.append(dict(target=str(L),proved=ok,visited=n,depth=dep))
  if not ok:break
 M=[]
 rr=F(181,5000); delta=18*max(F(x) for rr0 in e for x in rr0)
 assert rr*rr>=sum((abs(F(t))+F(e[i][j]))**2 for i,row in enumerate(z) for j,c in enumerate(row) if i!=j for t in c)
 tail=F(4)*rr*rr*(2*rr)/(6*(1-2*rr))
 err=7*delta/2 + delta*(2*rr+delta) # 1/4 ||Tc-T||F(||Tc||F+||T||F)
 for q in vals:
  if q["proved"]:
   x=F(q["target"])+tail+err
   u=sum(x**j/factorial(j) for j in range(9))+x**9/factorial(9)/(1-x/10)
   M.append(str(F((u*10000000).__ceil__(),10000000)))
 return dict(anchor_q=list(map(str,QR)),anchor_directed_lower=float(iv[0][0]),anchor_directed_lower_exact=str(F(float(iv[0][0]))),anchor_directed_upper=float(iv[0][1]),no_samples=True,optimizer_only_for_anchor=float(-opt.fun),bernstein=vals,certified_caps=M,log_tail=float(tail),log_box_error=float(err),raw_sha=PIN,pivot_sha=PIV)
if __name__=="__main__":print(json.dumps(main(*[Path(x).read_bytes() for x in sys.argv[1:]]),sort_keys=True))
