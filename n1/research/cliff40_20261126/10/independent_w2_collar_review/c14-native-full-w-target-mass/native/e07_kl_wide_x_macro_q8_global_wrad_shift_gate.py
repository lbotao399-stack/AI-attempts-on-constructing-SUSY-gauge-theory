from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
def d(v):s,m,e,_=v;return (-1)**s*F(m)*F(2)**e
def iv(v):return tuple(map(d,v))
def block(a):return [str(x)for x in a]
def get(p):return json.loads(p.read_text())
def sc(A,c):return min(c*A[0],c*A[1]),max(c*A[0],c*A[1])
def sm(A):return sum(a[0]for a in A),sum(a[1]for a in A)
def dd(A,B):return sm([A,sc(B,-1)])
p0=Path('e07_kl_wide_x_macro_q8_global_wrad_join.json')
pB=Path('e07_kl_wide_x_macro_q8_global_wrad_mass_interface.json')
pL=[Path(f'e07_kl_wide_x_macro_q8_global_wrad_shift_{k}_join.json')for k in (-1,1,2)]
S=get(pB);d0=get(p0);h=F(1,10**8);U=F(1,41472)
T=(-1,0,1,2)
nodes=[get(pL[0]),d0,get(pL[1]),get(pL[2])]
V=[iv(v['N'])for v in nodes]
for j,(k,v) in enumerate(zip(T,nodes)):
 if k:assert F(v['mass'])==k*h
 assert v['fresh_native_atoms']==499392 and len(v['pins'])>=204
assert V[1][0]>0
C=[]
for k in T:
 L=[F(1)]
 for a in T:
  if a==k:continue
  u=[F(0)]*(len(L)+1)
  for i,v in enumerate(L):u[i]-=a*v/(k-a);u[i+1]+=v/(k-a)
  L=u
 C.append(L)
P=[sm([sc(V[j],L[i])for j,L in enumerate(C)])for i in range(4)]
assert P[0]==V[1]
b01,b12,b23=(dd(V[i+1],V[i])for i in range(3))
b012,b123=(sc(dd(a,b),F(1,2))for a,b in ((b12,b01),(b23,b12)))
b0123=sc(dd(b123,b012),F(1,3))
Q=[V[1],sm([b01,b012,sc(b0123,-1)]),b012,b0123]
check=[(max(a[0],b[0]),min(a[1],b[1]))for a,b in zip(P,Q)]
assert all(a<=b for a,b in check)
R,M=F(S['R']),F(S['M'])
B=F(S['rem4'])
assert B==M*R/(R-U)*((U+2*h)/(R-2*h))**4
errs=[max(map(abs,v))*(U/h)**i for i,v in enumerate(check) if i>0]
E=sum(errs)+B
N=(V[1][0]-E,V[1][1]+E)
# D interpolation is not used. Uniform same-law log drift for the
# true, positive, uncut D is applied to exact m0 physical endpoints.
D=iv(d0['D']);logD=F(S['real_all_mass_D_log_margin'])
assert 0<logD<F('.081')
D=(D[0]*(1-logD),D[1]/(1-logD))
assert N[0]>0 and D[0]>0
Rr=(N[0]/D[1],N[1]/D[0])
print('common raw four true nodes', [list(map(float,x))for x in V])
print('exact raw cubic coeff [units t=m/h]', [list(map(float,x))for x in check])
print('continuous target raw terms and remainder', list(map(float,errs)),float(B))
print('full q=w,p,x,r,Q same-law true N and D; repaired range',list(map(float,N)),list(map(float,D)),list(map(float,Rr)))
out=dict(scope='native N6 beta8 anti-periodic Wilson-Majorana all p/r .002 caps, all x and marked q=w SU2, Q full less .001; all other exteriors frozen; entire physical real target mass; original spectral H and original true uncut D',target_mass=str(U),raw_N=block(N),true_D=block(D),ratio=block(Rr),variation=block(errs),contour_remainder=str(B),cubic_t=[block(v)for v in check],true_mass_nodes=[str(k*h)for k in T],raw_nodes=[block(v)for v in V],total_fresh_atoms=3*499392,inputs={p.name:sha256(p.read_bytes()).hexdigest() for p in [p0,pB,*pL]})
Path('e07_kl_wide_x_macro_q8_global_wrad_shift_gate.json').write_text(json.dumps(out,indent=2)+'\n')
