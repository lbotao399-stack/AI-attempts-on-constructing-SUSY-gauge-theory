from e07_kl_wide_x_macro_q8_global_arb import *
import e07_kl_wide_x_macro_q8_lib as N
from fractions import Fraction as F
from hashlib import sha256
import sys
Q2=((0,0,0,2),0)
S1=ports|{Q2[0],nbr(*Q2)};S2=pends|{Q2[0],nbr(*Q2)}
for a in S1:
 for b in S2:
  if (a,b) not in GF:GF[a,b]=N.gf(a,b)
s=Path('e07_kl_wide_x_macro_q8_rfull_pilot_run.py').read_text();exec(s[s.index('p_reader='):s.index('a=angular(Xc)[0]')])
zero=(0,0,0,0)
# The authenticated C has exactly six affine vector coordinates: x/r
# only, each one read max, no x*r word, zero at identity, no scalar.
Ubase={a:I for a in eds}|{Q2:I}
bb=[tuple(int(j==i)for j in range(4))for i in range(1,4)]
assert all(not nz(v)for v in Src(Ubase).values())
C=[Src(Ubase|{c:b})for c in (x,r)for b in bb]
Px,Pr=plist(x),plist(r); dx={v:i for i,v in enumerate(Px)};dr={v:i for i,v in enumerate(Pr)}
BR=[(orig,s,c)for s in range(4)for c in range(3)]
E4=list(range(4));E8=list(range(8));E24=list(range(24));E24b=list(range(24,48))
RGC=list(range(24));Rv=list(range(12,24))
ff={}
def ff0(a,sa,b,sb):
 k=(a,sa,b,sb)
 if k not in ff:ff[k]=cv(GF[a,b][sa][sb])
 return ff[k]
Fmat={}
def buildmat(oo,ii):
 k=(tuple(oo),tuple(ii))
 if k not in Fmat:
  Fmat[k]=acb_mat(len(oo),len(ii),[ff0(a,s,b,t)if c==d else 0 for a,s,c in oo for b,t,d in ii])
 return Fmat[k]
def fh(a,b):return factors(halves_of({a:b},(a,)),dx if a==x else dr,dx if a==x else dr)
def make2(U):
 U=U|{x:I,r:I}
 h=halves_of(U,(p,q,Q,Q2))
 B0=root_source(U)
 unique=lambda ls:list(dict.fromkeys(ls))
 OO=unique(Px+Pr+[a for zz in C for a,j in zz if nz(zz[a,j])]+[(dst,s,c)for _,dst,_,rs in h for s,c,v in rs])
 II=unique(Px+Pr+BR+[(src,s,c)for src,_,ls,_ in h for s,c,v in ls])
 oo={v:i for i,v in enumerate(OO)};ii={v:i for i,v in enumerate(II)}
 assert OO[:48]==II[:48]==Px+Pr
 Fm=buildmat(OO,II)
 L,R=factors(h,oo,ii)
 FL=Fm*L;RF=R*Fm; K=eye(len(h))+R*FL
 D=Fm-FL*K.solve(RF);P0=pf(K)
 B=acb_mat(len(II),4)
 for y,a in zip(B0,BR):
  for j,b in enumerate(y):B[ii[a],j]=cv(b)
 V=D*B
 cm=acb_mat(24,len(OO))
 for k,z in enumerate(C):
  for (a,j),v in z.items():
   if nz(v):cm[4*k+j,oo[a]]+=cv(v)
 G=cm*D;P=cm*V
 XX,XR,RX,RR=(block(D,a,b)for a,b in ((E24,E24),(E24,E24b),(E24b,E24),(E24b,E24b)))
 Yx,Yr=block(V,E24,E4),block(V,E24b,E4)
 Cx,Cr=block(G,RGC,E24),block(G,RGC,E24b)
 g0=acb_mat(6,1,[sum(P[4*k+j,j]for j in range(4))for k in range(6)])
 Zref=bt(XR,Yx)
 return XX,RX,RR,Yr,Cx,Cr,g0,Zref,P0
def upd(cfg,Xpoint):
 XX,RX,RR,Yr,Cx,Cr,g0,Zref,P0=cfg
 Lx,Rx,xt=Xpoint
 H=eye(8)+Rx*XX*Lx; Z=H.solve(Rx*Zref); Px0=P0*pf(H)
 Z0=block(Z,E8,E24);ZY=block(Z,E8,list(range(24,28)))
 Wc=Cx*Lx;Wr=RX*Lx
 G=RR-Wr*Z0;Y=Yr-Wr*ZY
 cb=Cr-Wc*Z0; cc=Wc*ZY
 w=g0-acb_mat(6,1,[sum(cc[4*k+j,j]for j in range(4))for k in range(6)])
 bx=acb_mat(4,24,[sum(xt[k]*cb[4*k+j,i]for k in range(3))for j in E4 for i in E24])
 wx=sum(xt[k]*w[k,0]for k in range(3))
 return G,Y,bx,block(cb,Rv,E24),wx,[w[k,0]for k in range(3,6)],Px0
def atom(conf,Rpoint):
 G,Y,Cx,Cr,g0,gr,P=conf
 L,R,Lx,lat,v=Rpoint
 T=eye(8)+R*G*L;Z=T.solve(R*Y);pf0=P*pf(T)
 # Pre-form r-dependent right contraction with x-updated C.
 X=(Cx+lat*Cr)*L*Z
 b=g0+sum(v[k]*gr[k]for k in range(3))-sum(X[j,j]for j in E4)
 assert b.imag.contains(0)
 return pf0*b.real,pf0
def wr(a):
 v=[cv(y)for y in a[1:]]; lat=acb_mat(4,12,[v[k] if j==t else 0 for j in E4 for k in range(3)for t in E4])
 l,r0=fh(r,a)
 return l,r0,a,lat,v
def wx(a):return (*fh(x,a),[cv(z)for z in a[1:]])
AR=[[(t,read(k)/12)for t in angular(read(z))] for z,k in zip(XX['nodes'],XX['weights'])]
AR=list(sum(AR,[]))
RR0=[[(t,read(k)/12)for t in angular(1-iv.mpf('2e-6')*read(z))]for z,k in zip(RR['nodes'],RR['weights'])]
RR0=list(sum(RR0,[]))
xr=[(wx(a),cvv(w))for a,w in AR]; rr=[(wr(a),cvv(w))for a,w in RR0]
qc=(iv.mpf(4)/5,0,0,iv.mpf(3)/5)
tmp=Path('e07_kl_paired_quiet_invariant_roster.json')
roster=json.loads(tmp.read_text())['rows']
ids=sorted(range(len(roster)),key=lambda k:abs(float(read(roster[k]['weight']).mid)),reverse=True)
def matdot(z,Z):return sum(cvv(a)*y for a,y in zip(z,Z))
qH=[];qD=[]
qb=[iv.mpf(3)/5,iv.mpf(4)/5,w[0]];s2=[a*a for a in qb]
mom=json.loads(Path('e07_kl_wide_x_macro_q8_global_wrad_moments.json').read_text())
G=cvv(read(PP['multiplier']))
for K in ('H','D'):
 wt=[]
 for j,a in enumerate(s2):
  b,c=[r for k,r in enumerate(s2)if j!=k]
  m=list(map(read,mom[K]))
  wt.append(cvv((m[2]-(b+c)*m[1]+b*c*m[0])/((a-b)*(a-c))))
 if K=='H':qH=wt
 else:qD=wt
def real(a):
 ff=F(a);return iv.mpf(ff.numerator)/ff.denominator
def go(i):
 X0=roster[i]
 U,V=(tuple(map(real,X0[k]))for k in ('U','V'))
 isline=not any(F(v) for v in X0['V'][2:])
 P=angular(pv[0]);actual_p=[]
 for j,z in enumerate(P):
  k=next(k for k,t in enumerate(P)if all((a+b).a<=0<=(a+b).b for a,b in zip(z[1:],t[1:])))
  if j<k:actual_p.append((z,P[k]))
 assert len(actual_p)==6
 Ns=[];Ds=[];t0=monotonic();count=0
 for m,b in enumerate(qb):
  bq=iv.sqrt(1-b*b)
  if isline:
   e=iv.sqrt(iv.mpf(3)/5)
   qrule=[( (b,bq*a,bq*iv.sqrt(1-a*a),0),cvv(real(h))) for a,h in ((0,'4/9'),(e,'5/18'),(-e,'5/18'))]
  else:qrule=[(v,arb(1)/12)for v in angular(b)]
  n,d=arb(0),arb(0)
  for j,(qv,qw) in enumerate(qrule):
   for i0,(p1,p2) in enumerate(actual_p):
    vv=[make2({p:P2,q:qv,Q:U,Q2:V})for P2 in (p1,p2)]
    nn,dd=arb(0),arb(0)
    for xx,wx0 in xr:
     conf1,conf2=[upd(v,xx)for v in vv]
     for rs,wr0 in rr:
      z0,z1=atom(conf1,rs),atom(conf2,rs)
      a=wx0*wr0
      nn+=a*(z0[0]+z1[0]);dd+=a*(z0[1]+z1[1])
      count+=2
    n+=qw*nn/12;d+=qw*dd/12
   print('receiver',i,'w radial-angle',m,j,'nodes',count,'seconds',monotonic()-t0,flush=True)
  Ns.append(n);Ds.append(d)
 n=G*sum(v*a for v,a in zip(Ns,qH));d=sum(v*a for v,a in zip(Ds,qD))
 weight=cvv(read(X0['weight']))
 out0=dict(physical_pair=i,Q=X0['U'],V=X0['V'],W=out(weight),mass=0,raw_N=out(n),pstar_D=out(d),weighted_N=out(n*weight),weighted_pstar_D=out(d*weight),atoms=count,row_seconds=monotonic()-t0,source_sha=sha256(Path(__file__).read_bytes()).hexdigest(),roster_sha=sha256(tmp.read_bytes()).hexdigest(),scope='true paired endpoint rows, actual p/r/x/w integration at fixed declared Q,V, exact original H moments; weighted pstar D is radial probe (not replaced true denominator).')
 assert count==3*(3 if isline else 12)*12*36**2
 Path(f'e07_kl_paired_quiet_receiver_{i}.json').write_text(json.dumps(out0,indent=2)+'\n')
 print('actual full p/r/x/w row',i,n,d,'weighted',n*weight,d*weight,flush=True)
def cold():
 s=Path('e07_kl_paired_quiet_native_anchor.py').read_text()
 outer={}
 exec(s[:s.index('ang={')],outer)
 for v in ((real('4/5'),real('3/5'),0,0),(real('4/5'),0,real('3/5'),0)):
  Cfg={p:pv,q:qc,Q:outer['U'],Q2:v}
  x0=outer['X'];r0=outer['R']
  nn,dd=atom(upd(make2(Cfg),wx(x0)),wr(r0))
  n,d=outer['make_arb']({p:pv,q:qc,x:x0,Q2:v})(outer['U'])(r0)
  assert n.overlaps(nn)and d.overlaps(dd)
  print('true old r→Q comparison',n,d,'new x→r',nn,dd,flush=True)
if __name__=='__main__':
 if sys.argv[1]=='cold':cold();print('roster ordered by actual impact',ids)
 else:
  for k in map(int,sys.argv[1:]):
   if not Path(f'e07_kl_paired_quiet_receiver_{k}.json').exists():go(k)
