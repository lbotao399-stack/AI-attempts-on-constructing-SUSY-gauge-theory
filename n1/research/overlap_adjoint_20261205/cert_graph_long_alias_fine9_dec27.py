"""Exact interval reduction to three longitudinal aliases for strongest q' pivot, fine9 ideal.
All trig uses rational Machin/Taylor enclosure from independent q interval checker.
Interval Gauss-Jordan inverses with certified nonzero pivots; no fixed-link approximation."""
import mpmath as mp, itertools as it, functools as ft, runpy, numpy as np, os
from pathlib import Path
mp.iv.dps=45
iv=mp.iv
z=iv.mpc(0);j=iv.mpc(0,1);one=iv.mpc(1)
ns={}
exec(Path('cert_q_principal_fine9_dec27.py').read_text().split('tabS=[];tabC=[]')[0],ns)
def frac(x):return iv.mpf(x.numerator)/x.denominator
def bound(p):return iv.mpf([frac(p[0]).a,frac(p[1]).b])
@ft.cache
def trig(n):
 a,b=ns['trig_box'](n,18);return bound(a),bound(b)
def sin(n):return trig(n%36)[0]
def cos(n):return trig(n%36)[1]
def ex(n):return cos(n)+j*sin(n)
def box(a):return (float(np.nextafter(float(a.a),-np.inf)),float(np.nextafter(float(a.b),np.inf)))
m=runpy.run_path(str(Path(__file__).with_name('check_overlap_q_hessian.py')))
def mat(a):return iv.matrix([[iv.mpc(float(np.real(t)),float(np.imag(t)))for t in row]for row in np.asarray(a)])
Ga=mat(m['Gamma']);gam=list(map(mat,m['G']));I=iv.eye(4);N=3;L=3;ls=[-1,0,1];F=12
def zeros(n,m):return iv.matrix(n,m)
def block(M,i,j,B):
 for a in range(B.rows):
  for b in range(B.cols):M[i+a,j+b]=B[a,b]
def diag(Bs):
 M=zeros(sum(b.rows for b in Bs),sum(b.cols for b in Bs));i=j=0
 for B in Bs:block(M,i,j,B);i+=B.rows;j+=B.cols
 return M
def sliceM(M,rows,cols):return iv.matrix([[M[a,b]for b in cols]for a in rows])
def adj(M):return iv.matrix([[iv.mpc(M[b,a].real,-M[b,a].imag) for b in range(M.rows)] for a in range(M.cols)])
def trace(M):return sum(M[a,a]for a in range(M.rows))
def inv(A):
 n=A.rows;G=zeros(n,2*n);block(G,0,0,A);block(G,0,n,iv.eye(n));pivs=[]
 for a in range(n):
  # Pivot lower bound for modulus squared, proof of exact nonzero.
  i=max(range(a,n),key=lambda q:float((abs(G[q,a])**2).a));p=G[i,a];lo=float((abs(p)**2).a);assert lo>0;pivs.append(lo)
  if i!=a:
   for c in range(2*n):G[i,c],G[a,c]=G[a,c],G[i,c]
  for c in range(2*n):G[a,c]=G[a,c]/p
  for b in range(n):
   if b==a:continue
   v=G[b,a]
   for c in range(2*n):G[b,c]=G[b,c]-v*G[a,c]
 # Left identity check intervals contain exact values.
 for a in range(n):
  for b in range(n):
   v=G[a,b];tar=int(a==b);assert v.real.a<=tar<=v.real.b and v.imag.a<=0<=v.imag.b
 print('inverse nonzero pivot modulus² lower',min(pivs),flush=True)
 return sliceM(G,range(n),range(n,2*n))
def W(q,m=5):return ((1+2*cos(q))/3)**m
# Exact coarse transverse covariance along three longitudinal aliases. κ=1.
k=[4+12*l for l in ls];d=[2-2*cos(a)for a in k];c=[W(a,6)/3 for a in k]
target=int(os.environ.get("ALIAS","0"))+1
D=[1/a for a in d];den=1+sum(c[a]**2*D[a]for a in range(N));v=[(D[a] if a==target else 0)-D[a]*c[a]*c[target]*D[target]/den for a in range(N)]
print('covariance column',list(map(box,v)),flush=True)
# Helicity +, components (mu=2,mu=3) amplitudes v_j and i v_j.
# s=+/- maps central aliased q=12*l to q=s*4+12*a.
def idx(x):return (x+1)%3
def fineP(q):
 H=Ga*(-cos(q)*I+j*sin(q)*gam[0]);return [(I-H)/2,(I+H)/2]
qs={b:[4*b+12*l for l in ls]for b in [0,1,-1]};E={b:[fineP(q)for q in qs[b]]for b in qs}
P={b:diag([x[1]for x in E[b]])for b in qs}
S={};H={}
for b in qs:
 f=[W(q)/iv.sqrt(3) for q in qs[b]];S[b]=zeros(4,F)
 for a in range(N):block(S[b],0,4*a,f[a]*I)
 if b==0:H[b]=(I-Ga)/2
 else:
  r=sum(f[a]**2*sin(qs[b][a])/(1-cos(qs[b][a]))for a in range(N))
  H[b]=(I+Ga*((1-r**2)*I+2*j*r*gam[0])/(1+r**2))/2
# Path S_1 zero, S_2 longitudinal as derived. Centered m=5 uniform convolutions.
weights=[1]
for _ in range(5):
 a=[0]*(len(weights)+2)
 for r,x in enumerate(weights):
  for y in range(3):a[r+y]+=x
 weights=a
S2=zeros(4,F)
for a,q in enumerate(qs[0]):
 coeff=z
 for r,w in enumerate(weights,-5):
  A=sum(v[l]*ex(k[l]*r)for l in range(N));A0=sum(v)
  # sigma²=5*(L²-1)/12 =10/3. Two equal-modulus transverse polarizations.
  barg=2*(abs(A)**2+A0**2)
  coeff+=iv.mpf(w)/3**5*ex(q*r)*barg
 block(S2,0,4*a,-iv.mpf(10)/3/iv.sqrt(3)*coeff*I)
# H1 perturbation. H2 seagull at combined zero momentum, same link.
HH={};P1={}
for b in [1,-1]:
 HH[b]=zeros(F,F);P1[b,0]=zeros(F,F)
 for a,l in enumerate(ls):
  for r,t in enumerate(ls):
   amp=v[idx(b*(l-t))]
   h=j*Ga*(gam[2]+b*j*gam[3])*amp
   block(HH[b],4*a,4*r,h)
   p1=(E[b][a][0]*h*E[0][r][1]+E[b][a][1]*h*E[0][r][0])/2
   block(P1[b,0],4*a,4*r,p1)
 P1[0,b]=adj(P1[b,0])
P2=zeros(F,F)
for a,l in enumerate(ls):
 for r,t in enumerate(ls):
  h2=Ga*(4*sum(v[n]*v[idx(ls[n]-(l-t))]for n in range(N)))
  x=(E[0][a][0]*h2*E[0][r][1]+E[0][a][1]*h2*E[0][r][0])/2
  for b in [1,-1]:
   for mid in range(N):
    hleft=adj(sliceM(HH[b],range(4*mid,4*mid+4),range(4*a,4*a+4)))
    hright=sliceM(HH[b],range(4*mid,4*mid+4),range(4*r,4*r+4))
    for o,m,i in it.product(range(2),repeat=3):
     if o==m==i:continue
     minority=1 if o+m+i==1 else 0
     dd=iv.mpf(2*minority-1)/4
     x+=2*dd*(E[0][a][o]*hleft*E[b][mid][m]*hright*E[0][r][i])
  block(P2,4*a,4*r,x)
# Exact interval projection identity as independent internal consistency.
res=P2-P[0]*P2-P2*P[0]-2*sum((P1[0,b]*P1[b,0]for b in [1,-1]),zeros(F,F))
for a in range(F):
 for b in range(F):
  x=res[a,b];assert x.real.a<=0<=x.real.b and x.imag.a<=0<=x.imag.b
Fp=[4*a+i for a in range(N)for i in [0,1]];Gm=[2,3];Ed=2*N+2
def mkR(Sa,rev,ord):
 R=zeros(Ed,F+4);AG=zeros(Ed,4)
 if ord==0:
  block(R,0,0,sliceM(iv.eye(F),Fp,range(F)));block(AG,len(Fp),0,sliceM(I,Gm,range(4)))
 block(R,len(Fp),0,sliceM(Sa,Gm,range(F)))
 block(AG,0,0,sliceM(adj(rev),Fp,range(4)))
 block(R,0,F,AG);return R,AG
R0={};AG0={};Q0={};Zinv={};M0={};N0={}
for b in qs:
 R0[b],AG0[b]=mkR(S[b],S[b],0);Q0[b]=diag([P[b],I-H[b]])
 G=R0[b]*Q0[b]*adj(R0[b]);Zinv[b]=inv(G)
 M0[b]=(I-H[b])*adj(AG0[b]);N0[b]=AG0[b]*H[b]
 Y0=-M0[b]*Zinv[b]*N0[b]
 for a in range(4):
  for ss in range(4):
   x=Y0[a,ss];assert x.real.a<=0<=x.real.b and x.imag.a<=0<=x.imag.b
R2,AG2=mkR(S2,S2,1);Q2=diag([P2,zeros(4,4)])
M2=(I-H[0])*adj(AG2);N2=AG2*H[0];Rb=R0[0];Qb=Q0[0];Gb=Zinv[0]
Z2=R2*Qb*adj(Rb)+Rb*Q2*adj(Rb)+Rb*Qb*adj(R2)
G2=zeros(Ed,Ed)
for b in [1,-1]:
 Q1=diag([P1[b,0],zeros(4,4)])
 Z1=R0[b]*Q1*adj(Rb)
 G2+=2*Gb*adj(Z1)*Zinv[b]*Z1*Gb
G2-=Gb*Z2*Gb
Y2=-M2*Gb*N0[0]-M0[0]*G2*N0[0]-M0[0]*Gb*N2
f=-trace(adj(sliceM(gam[1],[0,1],[2,3]))*sliceM(Y2,[0,1],[2,3]))/6
print('CERT graph f(v e3+i v e4) real',box(f.real),'imag',box(f.imag),flush=True)
assert f.real.a*f.real.b>0
# Graph reflection sends opposite helicity to negative; q' from rigorous outward q certificate.
DD=np.load('cert_q_scalar_clifford_p1000_bounds_dec27.npz');ai=np.where(np.all(DD['aliases']==[target-1,0,0,0],axis=1))[0][0];q=DD['Q'][ai,2,3];qq=iv.mpf([float(q[0]),float(q[1])]);cert=qq*f.real
print('CERT principal skew-pivot trace',box(cert),flush=True);assert cert.b<0
np.savez('cert_graph_long_alias_'+str(target-1)+'_fine9_bounds_dec27.npz',f=box(f.real),imag=box(f.imag),trace=box(cert),q=q)
