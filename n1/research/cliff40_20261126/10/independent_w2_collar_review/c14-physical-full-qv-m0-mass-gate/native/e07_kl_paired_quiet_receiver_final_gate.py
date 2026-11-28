from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from ast import literal_eval
import json
def enc(t):return list(map(str,t))
def dyadic(d):sg,n,e,_=d;return (1-2*sg)*F(n)*F(2)**e
def iv(d):return tuple(map(dyadic,d))
def sm(l):
 l=list(l);return sum(v[0]for v in l),sum(v[1]for v in l)
def sc(v,q):return min(v[0]*q,v[1]*q),max(v[0]*q,v[1]*q)
def mul(x,y):
 z=[a*b for a,b in product(x,y)];return min(z),max(z)
def dv(x,y):
 assert y[0]>0
 return mul(x,(1/y[1],1/y[0]))
def ix(x,y):
 v=max(x[0],y[0]),min(x[1],y[1]);assert v[0]<=v[1]
 return v
def get(p):
 p=Path(p);b=p.read_bytes();pins[str(p)]=sha256(b).hexdigest();return json.loads(b)
def f(p):
 p=Path(p);pins[str(p)]=sha256(p.read_bytes()).hexdigest();return pins[str(p)]
pins={}
A=get('e07_kl_paired_quiet_invariant_roster.json')
M=get('e07_kl_paired_quiet_wilson_moments.json')
assert f('e07_kl_paired_quiet_wilson_moments.py')==M['code_sha']
for p,b in A['pins'].items(): assert f(p)==b
seed=f('e07_kl_paired_quiet_receiver.py')
ows=[tuple(x)for x in A['basis']]
assert set(ows)=={(i,j,k)for k in range(5)for i in range(k%2,5-k,2)for j in range(k%2,5-k,2)}
M0={literal_eval(k):iv(z)for k,z in M['W'].items()}
assert set(M0)==set(ows) and M0[(0,0,0)]==iv(M['M'])
Qs=A['rows']; assert len(Qs)==19
def parse(t):
 u,v=[list(map(F,t[k]))for k in ('U','V')]
 assert sum(z*z for z in u)==sum(z*z for z in v)==1
 assert u[0]<1-F(1,2000000)
 z=sum(x*y for x,y in zip(u[1:],v[1:]))
 return (u,v,[u[0]**i*v[0]**j*z**k for i,j,k in ows])
V=[parse(q)for q in Qs]
assert len({tuple(q['U']+q['V'])for q in Qs})==19
Q=[[u[2][i]for u in V]+[F(i==j)for j in range(19)]for i in range(19)]
# Exact independent reconstruction of signed projection, not float fit.
for i in range(19):
 j=next(k for k in range(i,19)if Q[k][i])
 Q[i],Q[j]=Q[j],Q[i];v=Q[i][i];Q[i]=[x/v for x in Q[i]]
 for j in range(19):
  if j!=i:
   v=Q[j][i];Q[j]=[x-v*y for x,y in zip(Q[j],Q[i])]
assert all(q[:19]==[F(i==j)for j in range(19)]for i,q in enumerate(Q))
W=[ix(iv(a['weight']),sm(sc(M0[k],z)for z,k in zip(q[19:],ows)))for a,q in zip(Qs,Q)]
MM=M0[(0,0,0)]
for k,b in enumerate(ows):ix(M0[b],sm(sc(a,v[2][k])for a,v in zip(W,V)))
V0=[];V1=[];atoms=0;neg=0
for i,(a,w) in enumerate(zip(Qs,W)):
 j=get(f'e07_kl_paired_quiet_receiver_{i}.json')
 assert (j['physical_pair'],j['Q'],j['V'],j['mass'],j['source_sha'],j['roster_sha'])==(i,a['U'],a['V'],0,seed,pins['e07_kl_paired_quiet_invariant_roster.json'])
 nn=3*(3 if all(F(z)==0 for z in a['V'][2:]) else 12)*12*36**2
 assert j['atoms']==nn;atoms+=nn
 nn,dd=[ix(mul(w,iv(j[k])),iv(j[y]))for k,y in (('raw_N','weighted_N'),('pstar_D','weighted_pstar_D'))]
 assert iv(j['pstar_D'])[0]>0
 neg+=int(nn[1]<0);V0.append(nn);V1.append(dd)
assert atoms==5178816 and neg>0
N=dv(sm(V0),MM);Dp=dv(sm(V1),MM)
# Independent physical p-radial trace guard, with actual directed Fourier constants.
def lc(src,ks,sgram,kp,kps):
 t=get(src)
 for k,U in [('strong_free_K',ks),('strong_free_G_P_sq',sgram),('p_local',kp),('p_to_strong',kps)]:
  assert iv(t[k])[1]<U
 w=F('.004002');delta=F('.008')
 bs=2/(1-2*ks);J=2+sgram*bs
 gp=kp+kps**2*bs+w*J*J/(1-w*J)
 lg=4*gp*delta/(1-gp*delta)
 assert 0<lg<F('.04')
 return lg
def Dc(d,L):return d[0]*(1-L),d[1]/(1-L)
L=lc('e07_kl_wide_x_macro_q8_global_paired_quiet_constants.json',F('.469'),F('.200'),F('.296'),F('.107'))
D=Dc(Dp,L)
assert N[0]>0 and D[0]>0
R=dv(N,D)
old=get('e07_kl_wide_x_macro_q8_global_wrad_join.json')
Lo=lc('e07_kl_wide_x_macro_q8_global_wrad_mass_constants.json',F('.385'),F('.159'),F('.296'),F('.102'))
oldD=Dc(iv(old['D_pstar']),Lo)
oldN=iv(old['N'])
# Previous Q exclusion was represented as full-mass-normalized subtract,
# not division by the mass outside. Convert common original Haar units.
c=iv(M['q_cap_old'])
mass=mul(iv(M['gain']),(1-c[1],1-c[0]))
DR=mul(dv(D,oldD),mass);NR=mul(dv(N,oldN),mass)
print('N, D_pstar, physical D, repaired ratio',*[list(map(float,x))for x in (N,Dp,D,R)])
print('physical true q-mass common Haar normalization and D/new ratio',*[list(map(float,x))for x in (mass,DR,NR)],'negative signed rows:',neg,'directed atoms',atoms)
j=dict(scope='native AP N6 beta8 m0, p/r full .002 chord caps, x/w full SU2, Q outside chord .001 and V full SU2 original shared Wilson face uncut, all other links fixed',normalization='divide raw numerator and raw denominator by the same actual coupled Wilson mass on Q outside .001, V full. Denominator uncut in marked w only; Q cap stays removed.',total_atoms=atoms,negative_signed_rows=neg,complete_rows=list(range(19)),N=enc(N),D_pstar=enc(Dp),D_true=enc(D),repaired_ratio=enc(R),positive_true_D_log_radial_guard=str(L),phys_new_old_D_ratio=enc(DR),phys_new_old_N_ratio=enc(NR),pair_to_old_whole_q_wilson_mass=enc(mass),pins=pins)
Path('e07_kl_paired_quiet_receiver_final_gate.json').write_text(json.dumps(j,indent=2)+'\n')
