import contextlib,io,runpy,sys,json
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import comb
from opposite import Ib
sources={'fifth-full-den.py':'4c4fd16d08a1f079dbd3ea41f5321303f0fb4841c9ec231246b3bb3586587d36',
'fifth-full-den.json':'5c001e48f03eb919e3c68aac494b7161c1fc859a472e6f50f5f329c949cb25c9'}
for n,s in sources.items():assert sha256(Path(n).read_bytes()).hexdigest()==s
with contextlib.redirect_stdout(io.StringIO()):z=runpy.run_path('fifth-full-den.py',run_name='__main__')
c=z['c'];d=c['c'];base=c['a']; cv=(d['I'],d['ol'],d['sqr']);I,hi,sq=cv
B=z['sqrtup'];cm=z['cconj'];bs=d['batch'];RR=c['R']+z['RR'];LL=c['L']+z['LL']
K=z['L'];P=[bs(b,LL) for b in base['B3']];R=[bs(RR,b) for b in base['B0']]
X=[bs(a,b) for a in base['B3'] for b in base['B0']]
def frob(x):
 return B(sum((hi(sq(u)) for m in x for row in m for u in row),F(0)))
def op(x):
 a=len(x[0]);g=[[sum((cm(row[i])*row[j] for row in x),I(0)) for j in range(a)] for i in range(a)]
 return B(max(sum((B(hi(sq(v))) for v in row),F(0)) for row in g))
def sub(a,b):return [row[b] for row in K[a]]
pa=frob([[row[:48] for row in x] for x in P]);ph=frob([[row[48:] for row in x] for x in P])
ra=frob([x[:48] for x in R]);rh=frob([x[48:] for x in R])
p=frob(P);r=frob(R);x=frob(X)
BA=1/(1-2*op(sub(slice(0,16),slice(0,16))))
ha=op(sub(slice(16,20),slice(0,16)));ah=op(sub(slice(0,16),slice(16,20)))
e=op(sub(slice(16,20),slice(16,20)))+2*BA*ha*ah
pd=ph+2*BA*pa*ah;rd=rh+2*BA*ha*ra
bf=1/(1-2*z['l2']);bh=1/(1-2*e)
M=F(2,216)*(x+2*bf*p*r)
S=F(2,216)*pd*rd
Md=2*bh**2*S;Mdd=8*e*bh**3*S
g=2*e*bh
Pmax=1/(1-z['amax'])
# |(log Pf)'| <= 6*g and |(log Pf)''|<=6*g^2 (rank <=12).
eye=Pmax*M;der=Pmax*(Md+6*g*M)
cur=Pmax*(Mdd+12*g*Md+42*g*g*M)/2
Er=z['sqrtup'](z['T'][0][1]*z['T'][2][1])/4
bare=z['bare'];dl=z['Dlo']; fac=Er*bare[1]/dl
parts={}
for n,C in [(0,eye),(2,min(eye,der)),(4,min(eye,cur))]:
 # ||U_n||_2=1, expected tilted U_n=(n+1)I_{n+1}/I1.
 a,b=Ib(n+1,32);d,v=Ib(1,32)
 tau=min(F(n+1),F(n+1)*b/d)
 parts[n]=float(fac*tau*C)
answer=dict(status='FULL_Q_S_W_R_H_FIXED_EXTERIOR_ANGULAR_MAJORANTS',band_norms=dict(KEff=float(e),P_h_dressed=float(pd),R_h_dressed=float(rd),K_Ah=float(ah),K_hA=float(ha)),
 marked_cap=float(M),uniform_pf_cap=float(Pmax),source_tilt_Cauchy=float(Er),native_denominator_lower=float(dl),
 raw_F_caps_amplitude_E1_E2=list(map(float,[eye,der,cur])), normalized_mode_abs_upper=parts,
 method='exact degree, harmonic cancellation and full original q,s,r,w,h bare Wilson law; native denominator, fixed spectators only')

# A single L2 projection controls the sum; the two U_n are orthonormal in
# normalized S^3 Haar. Keep certified exact estimates, not rounded display.
tau={}
for n in (2,4):
 a,b=Ib(n+1,32);d,v=Ib(1,32)
 tau[n]=min(F(n+1),F(n+1)*b/d)
E={n:fac*tau[n]*min(eye,{2:der,4:cur}[n]) for n in (2,4)}
joint=fac*eye*B(sum(t*t for t in tau.values()))
caps={2:F(24431,10**6),4:F(31607,10**6),24:F(40,1000)}
assert E[2]<caps[2] and E[4]<caps[4] and joint<caps[24]
answer['certified_mode_caps_exact']={n:str(caps[n]) for n in caps}
answer['joint_mode_2_plus_4_upper_display']=float(joint)
print(json.dumps(answer))

