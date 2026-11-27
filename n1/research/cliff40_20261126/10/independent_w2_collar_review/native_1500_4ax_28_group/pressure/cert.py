from check import F,ln,bessel,mu,muh,z as z29
from mixed4 import *
import json
K=16; J=7; D=28
def ratios(k,n):
 a,b=bessel(1,k)
 return [(u/b,v/a) for u,v in [bessel(i+1,k) for i in range(n)]]
A=ratios(K,2*D+4); Y=ratios(J,D+3)
qlo=lambda q:F((10**24*q).__floor__(),10**24)
qhi=lambda q:F((10**24*q).__ceil__(),10**24)
def fuse(i,j):return range(abs(i-j),i+j+1,2)
mat={}
for src in (0,1,2):
 mat[src]=[[[sum((u+1)*A[u][t] for r in fuse(a,b) for u in fuse(r,src)) for b in range(D)] for a in range(D)] for t in (0,1)]
W0,W1,W2=mat[0],mat[1],mat[2]
def head(shift_site,obs,edge,t):
 fix=qlo if t==0 else qhi
 w=[F(1)]+[F(0)]*(D-1)
 for i in range(4):
  if i:
   op=[Y[j][t] if edge!=i-1 else (((Y[j-1][t] if j else bessel(0,J)[t]/bessel(1,J)[1-t])+Y[j+1][t])/2-Y[j][1-t]/J) for j in range(D)]
   w=[fix(max(F(0),a*b)) for a,b in zip(w,op)]
  sh=obs if i==shift_site else 0
  w=[fix(sum(z*v for z,v in zip(row,w))) for row in mat[sh][t]]
 return w[0]
# ||w_k||_infty <= 2^(3k/2) / z_k; true |χ_l| factors arise only in matrix elements.
zK=2*bessel(1,K)[0]/K
G=F(2**24)/zK
# For omitted l>=D, positive factorial bounds are geometric; derivative coefficient <= a_(D-1).
assert F(J,2*(D+1))<1
E=3*G**4*Y[D-1][1]
Zlo,Zhi=head(-1,0,-1,0)-E,head(-1,0,-1,1)+E
def m(s,ob,e):
 a,b=head(s,ob,e,0)-E,head(s,ob,e,1)+E
 return [(a/Zhi,b/Zlo),(a/(2*Zhi),b/(2*Zlo)),((a/Zhi+1)/4,(b/Zlo+1)/4)][ob]
a,b=m(0,1,-1),m(1,1,-1)
r0,r1=(4*m(0,2,-1)[1]-1)/3,(4*m(1,2,-1)[1]-1)/3
c0,c1=m(-1,0,0),m(-1,0,1)
assert all(F(0)<x<y<1 for x,y in (a,b,c0,c1))
D4=2*K*(a[1]+b[1])+J*(2*c0[1]+c1[1])-ln(Zlo)[0]-4*ln(zK)[0]-3*ln(2*bessel(1,J)[0]/J)[0]
D0=29*muh-ln(z29)[0]
a,b,c0,c1=qlo(a[0]),qlo(b[0]),qlo(c0[0]),qlo(c1[0])
r0,r1=qhi(r0),qhi(r1)
base=8*sum(n*mu**i*a**j*b**k*[F(1),c0,c1][e] for (i,j,k,e),n in tab.items())-nP*D4-nU*D0
L32=bessel(2,32)[0]/bessel(1,32)[1]
for row,n in rows.items():
 x=qlo(8*sum(c*mu**i*a**j*b**k for (i,j,k),c in row))
 T=48*sum(c*(1-(1-4*mu/29)**i*r0**j*r1**k) for (i,j,k),c in row)
 base+=n*(ln(2*bessel(1,x)[0]/x)[0]+L32*T/64)
p=base/(3*N**3)
print(json.dumps(dict(native_chain_length=4,chains=nP,paired_aligned_faces_by_role=[sum(v for key,v in tab.items() if key[-1]==e) for e in (1,2)],active_native_integrations=len(mixed),p0_lower=float(p),absolute_transfer_telescope_error=float(E),outer_mean=float(a),inner_mean=float(b),outer_pair_mean=float(c0),inner_pair_mean=float(c1)),indent=2))
assert p>F('4.56003218')
chi=(p-F('3.284345877'))/F(25,16)
B=(12+F(3,1259712))*(3-chi)/4
assert p-F('4.55832397559')>F('.00170821')
assert chi>F('.81643924') and B<F('6.550684')
print(json.dumps(dict(retained_strip_aux_upper=3.284345877,ambient_chi2_lower=float(chi),ambient_B_upper=float(B),within_genuine_thermal_gate=False),indent=2))
