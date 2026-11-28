"""Actual native unit grade, dominant h scalar, complete original spatial k=0 cubature."""
import argparse,time,os,sys
UNIT_ARGV=sys.argv[:]
sys.argv=sys.argv[:1]+["../e07_screw_lowN_true_shared_face/native.py","../legacy"]
from itertools import product
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
p=Path('fifth-spin2-four-cubic-pairs.py')
assert sha256(p.read_bytes()).hexdigest()=='78d67b9aad823c8f9b4adbdfa211bbee5a48fa43d8da4070611d44787c1c1e44'
t=p.read_text();exec(compile(t[:t.index('DQ0=edge')],str(p),'exec'),globals())
p=Path('fifth-spin2-unit-radial-rule.json')
assert sha256(p.read_bytes()).hexdigest()=='2efb21687d5a5e39bb405e88d98830793abbe2c04f2a4fadb7856d3f7bf4a6b6'
radial=json.loads(p.read_text())
def ri(a):return ivf(F(a[0]))+I([0,1])*ivf(F(a[1])-F(a[0]))
def deck(k):
 a=radial[k];return [(ri(x),ri(w)) for x,w in zip(a['physical_scalar_quaternion_nodes_exact'],a['positive_exact_weights_after_fold_exact'])]
arg=argparse.ArgumentParser();arg.add_argument('first',type=int);arg.add_argument('last',type=int);arg.add_argument('--control',action='store_true');a=arg.parse_args(UNIT_ARGV[1:])
assert 0<=a.first<a.last<=896
n0=time.perf_counter()
rrt=iv.sqrt(I(30));sma=iv.sqrt((15-2*rrt)/35);big=iv.sqrt((15+2*rrt)/35)
G_POLAR=[-big,-sma,sma,big];wg=[1/((1-z*z)*((140*z**3-60*z)/8)**2) for z in G_POLAR]

pool=[]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return [a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3)]
def prod(a,b):
 c=cross(a[1:],b[1:])
 return [a[0]*b[0]-dot(a[1:],b[1:])]+[a[0]*y+b[0]*x+z for x,y,z in zip(a[1:],b[1:],c)]
def blk(g,k):
 ds=[zt]*5;ds[(0,1,3)[k]]=delta(g)
 return take(DB(ds),JJ[k],JJ[k])
def basis24(*axes):
 t=[[I(0) for _ in range(24)] for _ in range(36)]
 for j,e in enumerate(axes):
  b,c,_=trans(e)
  for k in range(4):
   for i in range(3):t[12*j+3*k+i][8*j+2*k]=b[i];t[12*j+3*k+i][8*j+2*k+1]=c[i]
 return pack(t)
for iq,js,kw,iu,ivv,it in product(range(2),range(2),range(2),range(4),range(4),range(7)):
 id=len(pool)
 if id<a.first or id>=a.last:
  pool.append(None);continue
 qs,qwt=deck('q')[iq];ss,swt=deck('s_w')[js];ws,wwt=deck('s_w')[kw]
 ee=[I(1),I(0),I(0)]
 u,v=G_POLAR[iu],G_POLAR[ivv]
 ff=[u,iv.sqrt(1-u*u),I(0)]
 phi=2*iv.pi*it/7;b=iv.sqrt(1-v*v)
 gg=[v,b*iv.cos(phi),b*iv.sin(phi)]
 q=[qs]+[iv.sqrt(1-qs*qs)*z for z in ee];s=[ss]+[iv.sqrt(1-ss*ss)*z for z in ff];w0=[ws]+[iv.sqrt(1-ws*ws)*z for z in gg]
 Uv=prod(prod([qs]+[-z for z in q[1:]],w0),s)[1:]
 T=basis24(ee,ff,gg);TT=tr(T)
 dm=np.zeros((36,36),complex);de=np.zeros((36,36))
 for j,g in enumerate((q,s,w0)):
  v0,e0=blk(g,j);j0=12*j;dm[j0:j0+12,j0:j0+12]=v0;de[j0:j0+12,j0:j0+12]=e0
 Dp=M(M(TT,(dm,de)),T)
 hwt=[ivD(ivf(F(15,2)*hw)*qwt*swt*wwt*wg[iu]*wg[ivv]/7*(dot(n,Uv)**2-dot(Uv,Uv)/3)) for n,hw,_ in H]
 pool.append(dict(id=id,T=T,TT=TT,D=Dp,hwt=hwt,q=q,s=s,w=w0,dr0=(dm,de),value=d((0,0)),rx=0.,qx=0.))
deck0=[v for v in pool if v is not None]
Klink=take(K,jcat,ALL60);I60=idem(60);I24=idem(24)
# All rows have q vector along e0: factor out literal positive q radius exactly.
e0=[I(1),I(0),I(0)];s0=scalecomb(R,pack(e0))
n=0
for i,(r,dr,_) in enumerate(rr0):
 k=i//12+3;wr=ivD((weight(k)-weight(5-k))/12)
 Pn=scalecomb(P,pack(r[1:]));items=[scalecomb((F0[0][j],F0[1][j]),pack(e0)) for j in range(3)]
 fd=scalecomb(tuple(np.array([z[k] for z in items])for k in range(2)),pack(r[1:]))
 for j,(hdir,_,dh) in enumerate(H):
  d0=DB([zt,zt,dr,zt,dh]);fn,pf,_,_=fact(A(I60,M(d0,K)))
  sol_src=fn(M(d0,s0));J=fn(Jstd)
  KP=M(Klink,J);Pp=M(Pn,J);Rp=take(A(s0,M(K,sol_src),-1),jcat,F4);Fp=A(fd,M(Pn,sol_src),-1)
  for g in deck0:
   T,TT,D=g['T'],g['TT'],g['D']
   f,pr,rx,qx=fact(A(I24,M(D,M(M(TT,KP),T))))
   rad=ivD(g['q'][1]);rest=M(M(Pp,T),f(M(D,M(TT,Rp))))
   val=rad*d(pf)*d(pr)*diagmark(A(Fp,rest,-1));n+=1
   g['value']=g['value']+wr*g['hwt'][j]*val;g['rx']=max(g['rx'],rx);g['qx']=max(g['qx'],qx)
   if a.control and i in (0,13,35) and j in (0,9,25):
    h=[x]+[rh*z for z in hdir];q,s,w0=g['q'],g['s'],g['w']
    raw,er,_,_,pp,pe=cert(q,s,r,w0,h,delta(q),delta(s),dr,delta(w0),dh)
    assert olap(val,d((raw,er))) and olap(d(pf)*d(pr),d((pp,pe)))
 assert len(deck0)*26*(i+1)==n
 if (i+1)%3==0:print(json.dumps(dict(status="DIRECTED_PROGRESS",base_r_done=i+1,cells=n,seconds=time.perf_counter()-n0)),file=sys.stderr,flush=True)

for z in deck0:
 print(json.dumps(dict(row=z['id'],exact=intv(z['value']),display=fl(z['value']),inv_defect=z['rx'],det_defect=z['qx'])))
print(json.dumps(dict(status='NATIVE_K0_DIRECTED_SHARD',first=a.first,last=a.last,shared_rh_bases=936,geometries=n,control=a.control,seconds=time.perf_counter()-n0,
 exact=intv(sum((g['value'] for g in deck0),d((0,0)))),display=fl(sum((g['value'] for g in deck0),d((0,0)))))))

