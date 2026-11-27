from fractions import Fraction as Q
from math import factorial,prod,isqrt
from functools import lru_cache
import json
from pathlib import Path
from hashlib import sha256
exec(Path('native48_orbit_shell_sixth_sweep.py').read_text().split('base_components=')[0])
W0=json.loads(Path('native48_orbit_shell_sixth_width.json').read_text())
A=[b for b in components(S|Dcol[(1,1,0,1,0)]) if len(b)==168]
def bb(l):return Q(2,2**l*factorial(l+1)*prod(range(1,2*l+2,2)))
@lru_cache(None)
def improve(j):
 # Native shared cut fields have fixed sum h=6. For p=r_u*r_v in [a,b],
 # |u|+|v|≤2sqrt(1-p), so g≥(6−2sqrt(1-a))².
 # F^j/F normalized coefficient ratio vs g=0 decreases under MLR.
 best=Q(0)
 for i in range(100):
  # Rational upper sqrt on micro-grid
  N=(100-i)*10**10;x=isqrt(N);x+=(x*x<N)
  gl=(6-2*Q(x,10**6))**2
  vals=[gl**n/Q(4**n*factorial(n)*factorial(n+1)) for n in range(25)]
  tail=vals[-1]*Q(16,25*26)/(1-Q(16,26*27))
  f=sum(vals)
  v=sum(x*Q(factorial(n+1)*factorial(j+1),factorial(n+j+1)) for n,x in enumerate(vals))+tail
  best=max(best,Q(i+1,100)**j*v/f)
 return best
def angular(L,M,E_n):
 j=L+1
 # lambda0 / true pointwise F <= 2; successive value and k tails ratio <=1/2.
 e0=4*(2*j+1)*bb(j)*improve(j);e1=e0*(16+2*j)
 N=4
 # Product relative perturbs four unmarked crossing factors only.
 a=(1+e0)**N-1
 b=N*e1*(1+e0)**(N-1)+N*16*((1+e0)**(N-1)-1)
 # remaining projected scores, already accounted for removed factors' k derivative above
 s2=M*M+M;k0=E_n;k2=E_n*s2+2*M*M+M
 # Zhat denominators and final normalized log kss difference (s/sk vanish).
 err0=a
 errK=(k0*a+b + k0*a)/(1-a)
 errS=2*s2*a/(1-a)
 errKS=(k2*a+b*s2+k2*a)/(1-a)
 errLog=errKS+errK*s2+(k0+errK)*errS
 if L==7:assert errLog<Q('9.210e-7' if M==36 else '1.660e-7')
 if L==8:assert errLog<Q('2.527e-9' if M==36 else '4.553e-10')
 return dict(value=float(e0),k=float(e1),log_kss=float(errLog),
  states_plain=(L+1)**2,physical_radial_mode_rank=sum((2*j+1)*(25-j) for j in range(L+1)))
def mults(L):
 d={0:1}
 for _ in range(4):
  new=Counter()
  for j,a in d.items():
   for o in range(L+1):
    for p in range(abs(j-o),j+o+1):new[p]+=a*(25-o)
  d=new
 return [d[i] for i in range(3)]
R=[]
for i,W in enumerate(A):
 Q0=W0['results'][i]['primal_explicit']['real_fill_order'];cand=[]
 for v,t in Q0:
  B={tuple(p[1:]) for p in t}
  if len(B)!=5:continue
  K=components(W-B)
  if len(K)==2:cand.append((max(map(len,K)),sorted(B)))
 B=set(min(cand)[1]);K=sorted(components(W-B),key=len)
 assert list(map(len,K))==[74,89]
 lone=[b for b in B if not(go[b]&K[0])]
 assert len(lone)==1;B.remove(lone[0])
 L,H=sorted(components(W-B),key=len);assert (len(L),len(H),len(B))==(74,90,4)
 cross=[];local=[]
 for y,f in C1.items():
  x={tuple(o['site']) for o in f['odd']}&W
  if len(x)>1 and x&B:
   assert len(x)==2 and len(x&B)==1
   T=[o for o in f['odd'] if o['phase'] or tuple(o['site']) in x]
   row=[y,sorted(x&B)[0],sorted(x-B)[0],T,sum(o['sign'] for o in f['odd'] if tuple(o['site']) not in x)]
   (cross if x&H else local).append(row)
 assert len(cross)==4 and len(local)==12 and {tuple(x[1]) for x in cross}==B
 assert all(len(x[3])==2 and all(y['phase']==0 and y['sign']==1 for y in x[3]) for x in cross)
 M=tagcount(W)
 E_n=sum(8 for f in C1.values() if any(tuple(o['site']) in W for o in f['odd']))+sum(len(set(neighbors(w))-C1.keys()) for w in W)
 R.append(dict(first=min(W),balanced_4_cut=sorted(B),left=sorted(L),right=sorted(H),cross=cross,cut_left_factors=local,raw_expanded_edge_count=E_n,source_marks=M,
  hard_angular_caps={j:{**angular(j,M,E_n),'four_leg_CG_multiplicities_J012':mults(j)} for j in range(3,11)}))
print(json.dumps(dict(source=sha256(P.read_bytes()).hexdigest(),half_cut=R),indent=2))
