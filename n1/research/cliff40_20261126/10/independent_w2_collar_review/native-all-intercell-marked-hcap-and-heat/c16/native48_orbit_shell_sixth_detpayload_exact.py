from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from math import factorial,prod,comb
import json,csv
G=json.load(open('native48_orbit_shell_sixth_detpayload_geom_125.json'));H=json.load(open('native48_orbit_shell_sixth_detpayload_geom_131.json'))
assert all(G[k]==H[k] for k in G if k!='input')
for n,o in [(125,G),(131,H)]:assert sha256(Path(f'native48_orbit_shell_sixth_detpayload_input_{n}.txt').read_bytes()).hexdigest()==o['input']
assert G['source_form']==[7,1,3,1] and G['contact_odd']==[3,7,4,5] and G['removed_literal_fixed_unary']==[2,7,4,5]
assert G['pair_edge_types']==[[8,6,6,8],[8,6,6,8],[8,8]]
assert len(G['all36_new_C1'])==36 and len(G['detached_10'])==10 and len(G['raw_marks'])==3
assert G['paths'][0][2]==G['contact_odd'] and G['paths'][0][1]==G['source_hook_odd']
E={}
for a,b,h in ([a,b,h] for P,T in zip(G['paths'],G['pair_edge_types']) for a,b,h in zip(P,P[1:],T)):
 E.setdefault(tuple(a),[]).append(h);E.setdefault(tuple(b),[]).append(h)
for a,b in G['unmarked_stem']:E.setdefault(tuple(a),[]).append(6);E.setdefault(tuple(b),[]).append(6)
assert max(48+24*len(U)+sum(58 if h==8 else 24 for h in E[tuple(q)])+3+(24 if q==G['contact_odd'] else 0) for q,d,U in G['local_terms'])<=249
for p in range(3):
 j=25;f=Q(2*j*64**(j-p),factorial(j-p)*4**j*factorial(j+1))
 assert f/(1-Q(16,(j+1-p)*(j+2)))<Q('1e-18')
assert Q(3**5*5**49,factorial(49))/(1-Q(5,50))<Q('1e-26')
assert Q(3*121*25,factorial(25))/(1-Q(1,26))<Q('1e-17')
assert Q(3*121*30,factorial(27))/(1-Q(1,28*29))<Q('1e-20')
def b(l):return Q(2,2**l*factorial(l+1)*prod(range(1,2*l+2,2)))
def a(l):return Q(9,prod(range(1,2*l+2,2)))
# Omission in unmarked companion paths. Positive composing through radial local
# bodies preserves the pointwise normalized tail; multiplying source jets/score costs <1e7.
j=10;esc=Q(2*729*(2*j+1),prod(range(1,2*j+2,2))**2)
assert 3*esc*10**7<Q('5e-9')
# Omission in the two actual arcs to q from the conditional y: both legs have
# ell>=8 if max(l,d)>9 and the source insertion has j<=2. The longer arc has
# one F6, two literal primitive kernels and positive other companion theta term.
m=8; e=Q(10*(2*m+1)*(2*m+5))*b(m)*a(m)**2*b(m-2)
assert e*10**18<Q('1e-16')
# Positive Taylor padding for all primitive and unary terms, plus omitted sectors;
# separate source-free value because it is also the denominator for higher channels.
pbase=Q('1e-14');pjet=Q('5.1e-9')
assert Q(50)*Q('1e-17')*(1+Q('1e-17'))**50+3*esc+e*10**18<pbase
assert 3*esc*10**7+e*10**18+Q('1e-10')<pjet
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
 v=[x*y for x in a for y in b];return min(v),max(v)
def div(a,b):assert b[0]>0;return mul(a,(1/b[1],1/b[0]))
def pad(a,e):return a[0]-e,a[1]+e
def out(a,n=12):
 d=10**n;return [float(Q(a[0]*d//1,d)),float(Q(-(-a[1]*d//1),d))] 
def outstr(a):
 # Exact integer exponent expressed with 19 positive significant places;
 # value is outward on a decimal grid without casting an endpoint to float.
 mag=max(abs(a[0]),abs(a[1]));e=len(str(mag.numerator))-len(str(mag.denominator))-18
 d=Q(10**e) if e>=0 else Q(1,10**(-e))
 return [str(a[0]//d)+'e'+str(e),str(-(-a[1]//d))+'e'+str(e)]
def read(n):
 D={}
 for row in csv.reader(open(f'native48_orbit_shell_sixth_detpayload_raw_{n}.csv')):
  a=tuple(map(int,row[:3]));r=list(map(Q,row[3:]));assert len(r)==4
  D[a]=[pad(tuple(r[i:i+2]),Q('1e-19')*max(map(abs,r[i:i+2]))) for i in (0,2)]
 assert len(D)==103
 return D
A,B=read(125),read(131)
assert set(A)==set(B) and all(max(x[0],y[0])<=min(x[1],y[1]) for k in A for x,y in zip(A[k],B[k]))
C={}
for (f,l,i),R in A.items():
 if i<0:g=A[0,0,-1][0][1]
 elif f==4:g=A[4,0,0][0][1]
 else:
  deg=24-l
  g=sum(Q(comb(deg,i)*comb(l,j-i),comb(24,j))*A[0,0,j][0][1] for j in range(i,i+l+1))
  # r^l/(2l+1) cannot exceed 1/(2l+1).
  g/=2*l+1
 g/=1-pbase
 C[f,l,i]=(pad(R[0],(pbase if f==0 or (f,l,i)==(4,0,0) else pjet)*g),pad(R[1],pjet*g))
# Correct centered +43 only after using same-law jet ratios.
def reduced(N,D):
 n,nk=N;d,dk=D
 x=div(n,d);xd=sub(div(nk,d),mul(x,div(dk,d)))
 return x,xd
D0=C[0,0,-1]
values={f:reduced(C[i,l,-1],D0) for f,i,l in [('s_l1',1,1),('ss_l0',2,0),('ss_l2',3,2)]}
assert values['s_l1'][0][0]>0 and values['ss_l2'][0][0]>0
# Restored actual detached partition matches independently contracted global theta law.
old=reduced(C[4,0,1],C[4,0,0])[1]
O=json.load(open('native48_orbit_shell_sixth_detached_exact.json'))['whole10_haar_actual_detached_log_kss']
assert max(old[0],Q(str(O[0])))<=min(old[1],Q(str(O[1])))
rows={','.join(map(str,key)):[outstr(x) for x in val] for key,val in C.items() if key[2]>=0 and key[0]<4}
assert len(rows)==97
pos1=sum(C[1,1,i][0][0]>0 for i in range(24));pos2=sum(C[3,2,i][0][0]>0 for i in range(23))
print(json.dumps(dict(actual_contact=G['contact_odd'],actual_fixed_unary_removed=G['removed_literal_fixed_unary'],
 scale='multiply raw by 256^13 for physical units; k physical = 256^13*(output_k-43*output_value)',
 moments={'0':'base','1':'first source','2':'second scalar','3':'second quadrupole'},
 actual_97_dual_endpoint_payloads=rows,positive_dipole_moment_count=pos1,positive_quadrupole_moment_count=pos2,
 anchored_u0_conditional_profile_vs_base={k:[out(v[0]),out(v[1])] for k,v in values.items()},
 restored_original_detached_log_kss=out(old),both_rules_actual_103_duals_overlap_count=206,
 raw_value_relative_error_pad_to_base=float(pbase),raw_other_relative_error_pad_to_base=float(pjet),
 detached_source_mark_count=3,full80_or_near_payload_not_claimed=True),indent=2))
