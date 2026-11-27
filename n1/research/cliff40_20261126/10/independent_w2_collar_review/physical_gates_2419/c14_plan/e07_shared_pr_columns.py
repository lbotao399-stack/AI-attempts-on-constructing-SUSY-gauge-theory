from fractions import Fraction as Q
from math import factorial
from hashlib import sha256
import json,sys
from pathlib import Path

anchors={
 'native_wilson':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e',
 'native_ward':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d',
 'native_ap_midpoint':'d3b2bcc32e138af30c90fe96787e70076ef550d326c75096ccedca45cfca9a18',
 'stage25_transfer':'2957edc0d24f105e3a76027259bd089a6a7ae08cb2b47fe95d146829b0970de3',
 'thick_slab':'b99b8552cf78ab1f6950c7e0641eb22c2e538986c24b71224e905824a6108f6f',
 'forward_leaf':'67c760a9f005b8ffc1bd0d72fff17049c1d46f92d387a9610dd8e89bfc12402b',
 'backward_leaf':'c94d53b39df9bd7f629f7f744da1ab34845d3e4b1466378ee24defefd9daeadb'}
def protocol():
 legs=[dict(t_in=t,t_out=(t+1)%6,beta=8,m='0',kappa='1/8',fermion_phase=-1 if t==5 else 1,
      K='wilson_beta8_link_Haar_mass1', F='adjoint_Majorana_native',
      projection='global_Gauss_at_trace', local_source_color='exposed_not_projected') for t in range(6)]
 leaf=[]
 # Store ordered phase pieces individually, including kernel derivative and optional Haar move.
 for r,d in ((2,1),(3,-1)):
  for name,t0,Fsg,dsg,rots in (
     ('future',r+2,1,-1,(0,3)),('past',r-1,-1,1,(1,2))):
   for ix,rot in enumerate(rots):
    for t,lsg in ((r,-1),(r+1,1)):
     leaf.append(dict(J_r=r,source_orientation=name,end_time=t0,x_offset=ix,
       rotation=rot,derivative_side='L' if ix==0 else 'R',Lambda_time=t,
       D4_sign=d,F_sign=Fsg,lambda_sign=lsg,literal_kernel_sign=dsg,
       derivative_relocation='keep_on_literal_kernel',ibp_sign_if_relocated=-1,
       magnitude_full_D4='1/32',magnitude_in_KJ='1/16',projection='Cgamma0',m='0',odd_order='pinned_native_no_reorder'))
 return dict(model='original_N6_AP_m0_D4',Ns=6,Nt=6,denominator='original_uncut_Tr_phys_T6',
          seam='5->0',projection='Cgamma0',marked_bond=[0,0,0,1],
          operand_routes=['A_dagger=W_B_dagger K M','B_dagger= M T K_J_dagger - M K_J_dagger T'],
          legs=legs,leaves=leaf,anchors=anchors)
def validate(p):
 if p!=protocol():raise ValueError('native protocol pin mismatch')
 return 'STRUCTURE_ONLY; NO AP VALUE'
def verify_archives(base_dir=None):
 a=Path('/tmp/susy-near-zero-archive.FvCEaK')
 b=Path('/tmp/susy-e07-d4.9yRFVkr3/sampled_d4_protocol')
 r=Path('/tmp/susy-173-input.fZjJga')
 refs=dict(native_wilson=a/'wilson_gauge.py',native_ward=a/'ward_sample.py',
 native_ap_midpoint=b/'archive_full_ap_time/portable/replay.py', stage25_transfer=r/'c14-transfer.md',
 thick_slab=b/'e07_thick_transfer/README.md', forward_leaf=r/'E07_NATIVE_SLAB_HEAT_DERIVATIVE.md',
 backward_leaf=r/'E07_NATIVE_BACKWARD_LEAF.md')
 assert all(sha256(refs[k].read_bytes()).hexdigest()==v for k,v in anchors.items())
 return len(refs)
base=protocol(); assert validate(base)
print('verified actual archived bytes',verify_archives())
b=json.loads(json.dumps(base));b['legs'][5]['fermion_phase']=1
try:validate(b);assert False
except ValueError:pass
b=json.loads(json.dumps(base));b['leaves'][1]['m']='-1/5184'
try:validate(b);assert False
except ValueError:pass
b=json.loads(json.dumps(base));b['leaves'][5]['literal_kernel_sign']*=-1
try:validate(b);assert False
except ValueError:pass
b=json.loads(json.dumps(base));b['legs'][2]['projection']='Fock_vacuum'
try:validate(b);assert False
except ValueError:pass
if len(sys.argv)>1:
 p=json.loads(Path(sys.argv[1]).read_text())
 print(validate(p))
else:
 print('native plan forward+backward',len(base['leaves']),'tags; phase, m, direction negative controls pass')
 Path('e07_shared_pr_source_plan.json').write_text(json.dumps(base,indent=2)+'\n')
def tr(A):return sum(A[i][i]for i in range(len(A)))
def T(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(row,col))for col in zip(*B)]for row in A]
def diff(A,B):return [[x-y for x,y in zip(a,b)]for a,b in zip(A,B)]
def diag(xs):return [[x if i==j else Q(0)for j in range(len(xs))]for i,x in enumerate(xs)]
def inv(M):
 n=len(M); A=[list(x)+list(y)for x,y in zip(M,diag([Q(1)]*n))]
 for i in range(n):
  j=next(k for k in range(i,n)if A[k][i])
  A[i],A[j]=A[j],A[i];u=A[i][i];A[i]=[v/u for v in A[i]]
  for j in range(n):
   if j!=i:
    u=A[j][i];A[j]=[v-u*w for v,w in zip(A[j],A[i])]
 return [x[n:]for x in A]
def I(n,N=110):
 a=Q(4**n,factorial(n));s=a
 for k in range(1,N+1):a*=Q(16,k*(k+n));s+=a
 return s,s+a*Q(16,(N+1)*(n+N+1))/(1-Q(16,(N+2)*(n+N+2)))
a,b=I(1);vv=[]
for n in range(5):
 c,d=I(n+1); lo=(c/b)**4;hi=(d/a)**4
 if n==0:vv.append(Q(1)); continue
 v=(lo+hi)/2; vv.append(v)
 assert lo<=v<=hi
K=diag(vv)
# Heat values native exact intervals; noncommuting finite mixing is a declared algebra fixture, not native V measured.
M=[[Q(3) if i==j else Q(1,(i+j+4))for j in range(5)]for i in range(5)]
P=diag([Q(1)]*3+[Q(0)]*2);Id=diag([Q(1)]*5)
Qb=[r[:3]for r in M]
G=mul(T(Qb),Qb); Gi=inv(G);PR=mul(mul(Qb,Gi),T(Qb))
assert PR==T(PR) and mul(PR,PR)==PR
E=diff(Id,PR); assert mul(mul(P,M),E)==diag([Q(0)]*5)
assert mul(mul(P,M),diff(Id,P))!=diag([Q(0)]*5)
Tm=mul(mul(M,K),M);Tm3=mul(mul(Tm,Tm),Tm)
a=mul(K,M);cn=[Q(n*(n+2))for n in range(5)]
def compressed_raw(A,weights):
 L=mul(A,Qb); return tr(mul(Gi,mul(mul(T(L),diag(weights)),L)))
def compressed_pr(A,weights):
 L=mul(A,PR);return tr(mul(mul(T(L),diag(weights)),L))
for A,d in ((Tm3,[Q(1)]*5),(a,cn),(a,[c*c/256 for c in cn])):
 assert compressed_raw(A,d)==compressed_pr(A,d)
z=compressed_raw(Tm3,[Q(1)]*5);l=compressed_raw(a,cn);r=compressed_raw(a,[c*c/256 for c in cn])
assert z>0 and l>0 and r>0
print('five true physical plaquette irreps + explicit non-native mixing control: rank 3 physical input Gram matches 5x5 projector on Z, gradient, tagged Hessian; ratios',float(l/z),float(r/z))
