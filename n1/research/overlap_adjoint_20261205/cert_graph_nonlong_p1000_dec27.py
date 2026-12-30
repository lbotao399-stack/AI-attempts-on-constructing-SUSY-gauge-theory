"""Interval sparse projected graph response for all nonlong fine9 p1000 alias orbits.
Exact finite ideal only. External soft spin central q=0; S1 path derivative factorized."""
import numpy as np,itertools as it,functools as ft,time
from pathlib import Path
ns2={}
exec(Path('cert_graph_principal_fine9_dec27.py').read_text().split('# Exact coarse transverse covariance')[0],ns2)
iv=ns2['iv'];z=ns2['z'];j=ns2['j'];one=ns2['one'];sin=ns2['sin'];cos=ns2['cos'];ex=ns2['ex'];box=ns2['box'];Ga=ns2['Ga'];gam=ns2['gam'];I=ns2['I'];zeros=ns2['zeros'];block=ns2['block'];diag=ns2['diag'];sliceM=ns2['sliceM'];trace=ns2['trace'];adj=ns2['adj'];inv=ns2['inv'];ls=ns2['ls']
sq3=iv.sqrt(3);Pplus=(I+Ga)/2;Pminus=(I-Ga)/2;perms=list(it.permutations(range(4)))
def conj(x):return iv.mpc(x.real,-x.imag)
def prod(xs):
 y=iv.mpf(1)
 for x in xs:y*=x
 return y
@ft.cache
def W(q):
 q=q%36
 if q==0:return iv.mpf(1)
 if q in (12,24):return iv.mpf(0)
 return ((1+2*cos(q))/3)**5
@ft.cache
def line(q,k):
 q=q%36;k=k%36
 if k==0:
  if q in (0,12,24):return z
  deriv=-iv.mpf(10)/3 * sin(q)*((1+2*cos(q))/3)**4
  return -j*deriv
 return (W(q+k)-W(q))/(ex(k)-1)
@ft.cache
def pathcoeff(q,k):
 out=[z for _ in range(4)]
 for perm in perms:
  for t,mu in enumerate(perm):
   out[mu]+=prod(W(q[d]+k[d])for d in perm[:t])*line(q[mu],k[mu])*prod(W(q[d])for d in perm[t+1:])/24
 return tuple(j*x/sq3 for x in out)
def S1(q,k,v):return sum(a*b for a,b in zip(pathcoeff(tuple(q),tuple(k)),v))
@ft.cache
def fineP(q):
 h=3-sum(cos(n)for n in q);s=[sin(n)for n in q];e=iv.sqrt(h**2+sum(a*a for a in s))
 H=Ga*(h*I+sum((j*a*g for a,g in zip(s,gam)),zeros(4,4)));return (I-H/e)/2,(I+H/e)/2,e
# exact 8x8 longitudinal core for b±1
F=12;Fp=[4*a+i for a in range(3)for i in [0,1]];Gm=[2,3];Ed=8
Gcore={};Rcore={};AGcore={};Hcoarse={};Pcore={};qc={}
for b in [1,-1]:
 qs=[(b*4+12*l,0,0,0)for l in ls];qc[b]=qs
 Ps=[fineP(q)[1] for q in qs];Pcore[b]=Ps
 f=[W(q[0])/sq3 for q in qs];S=zeros(4,F)
 for a,c in enumerate(f):block(S,0,4*a,c*I)
 r=sum(f[a]**2*sin(qs[a][0])/(1-cos(qs[a][0]))for a in range(3))
 H=(I+Ga*((1-r**2)*I+2*j*r*gam[0])/(1+r**2))/2;Hcoarse[b]=H
 R=zeros(Ed,F+4);AG=zeros(Ed,4);block(R,0,0,sliceM(iv.eye(F),Fp,range(F)));block(R,len(Fp),0,sliceM(S,Gm,range(F)))
 block(AG,0,0,sliceM(adj(S),Fp,range(4)));block(AG,len(Fp),0,sliceM(I,Gm,range(4)));block(R,0,F,AG)
 Q=diag([diag(Ps),I-H]);G=inv(R*Q*adj(R));Gcore[b]=G;Rcore[b]=R;AGcore[b]=AG
# Exact projected external Y2 Schur factor, no S2 or H2 after project.
def response(k,v):
 Y=zeros(4,4)
 for b in [1,-1]:
  kb=tuple(b*n for n in k);amp=v if b==1 else [conj(x)for x in v];back=[conj(x)for x in amp]
  H1=Ga*sum((j*amp[mu]*ex(-kb[mu]//2)*(cos(kb[mu]//2)*gam[mu]-j*sin(kb[mu]//2)*I)for mu in range(4)),zeros(4,4))
  Pm,Pp,e=fineP(kb)
  Pin=Pm*H1*Pminus/(1+e)
  Pout=Pplus*adj(H1)*Pp/(1+e)
  P2=Pplus*adj(H1)*(Pm-Pp)*H1*Pminus/(1+e)
  lam=S1((0,0,0,0),kb,amp)
  eta=S1(kb,tuple(-n for n in kb),back)
  # T_selected R† and selected Z1V, scalar inverse fine P++.
  Tsel=sliceM(sq3*Pout,range(4),[0,1])
  Zsel=sliceM(sq3*Pin+3*conj(eta)*Pp*Pminus,[0,1],range(4))
  Gsel=1/Pp[0,0] # upper fine spectral block is scalar
  contract=Tsel*Zsel*Gsel
  # Core T_b due coarse column and Z1V from pure S1 longitudinal tails.
  Tlong=sq3*conj(lam)*Pplus*(I-Hcoarse[b])*adj(AGcore[b])
  V=zeros(F+4,4)
  for a,q in enumerate(qc[b]):
   el=S1(q,tuple(-n for n in kb),back)
   block(V,4*a,0,3*conj(el)*Pcore[b][a]*Pminus)
  Zlong=Rcore[b]*V;blockterm=zeros(Ed,4);block(blockterm,6,0,sliceM(sq3*lam*Pminus,[2,3],range(4)));Zlong+=blockterm
  contract+=Tlong*Gcore[b]*Zlong
  Y+=3*P2+6*sq3*conj(eta)*Pout*Pminus-2*contract
 f=-trace(adj(sliceM(gam[1],[0,1],[2,3]))*sliceM(Y,[0,1],[2,3]))/6
 return f
D=np.load('cert_q_scalar_clifford_p1000_bounds_dec27.npz');Q=D['Q'];al=D['aliases'];lookup={tuple(n):a for a,n in enumerate(al)}
ref=np.load('fine9_skew_pivot_1000.npz')['parts'];refs={int(r[0]):r[-1] for r in ref}
def interval(a):return iv.mpf([float(a[0]),float(a[1])])
def count(l):
 a,b,c,d=l;assert c>=0 and d>=c;return (1 if b==0 else 2)*(1 if d==0 else 4)
ans=iv.mpf(0);rows=[]
for l in it.product(range(-1,2),range(2),range(2),range(2)):
 if l[2]>l[3]or not any(l[1:]):continue
 k=tuple((4*np.array([1,0,0,0])+12*np.array(l)).tolist());a=lookup[l];A=-Q[a, ...,::-1]
 piv=np.unravel_index(np.argmax(abs(A.mean(axis=-1))), (4,4));r,s=piv
 pv=interval(A[r,s]);assert not pv.a<=0<=pv.b
 delta=sum(2-2*cos(x)for x in k)
 x=[ex(k[n]//2)*interval(A[n,r])/delta for n in range(4)];y=[ex(k[n]//2)*interval(A[n,s])/delta for n in range(4)]
 fp=response(k,[a+j*b for a,b in zip(x,y)]);fm=response(k,[a-j*b for a,b in zip(x,y)])
 tr=-(fp.real-fm.real)/(2*pv);mult=count(l);ans+=mult*tr
 lo,hi=box(tr);print('alias',l,'weight',mult,'interval',(lo,hi),'old',refs[a],'imag',box(fp.imag),box(fm.imag),flush=True)
 assert lo<=refs[a]+1e-13 and hi>=refs[a]-1e-13
 rows.append([*l,mult,lo,hi])
print('CERT nonlong sum',box(ans),'absolute bound',sum(r[4]*max(abs(r[5]),abs(r[6]))for r in rows),'multiplicities',sum(r[4]for r in rows),flush=True)
assert sum(r[4]for r in rows)==78 and ans.b<0
np.savez('cert_graph_nonlong_p1000_bounds_dec27.npz',rows=rows,total=box(ans))
