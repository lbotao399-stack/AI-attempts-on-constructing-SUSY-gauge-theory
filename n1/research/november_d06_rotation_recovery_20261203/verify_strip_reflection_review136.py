#!/usr/bin/env python3
"""Independent exact finite fixtures for fundamental-strip and box argument.
Not a numerical test of the Wilson prior or proof of the analytic entropy bound.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import hashlib
from math import isqrt
HERE=Path(__file__).resolve().parent
SCOPE=Path('n1/research/november_d06_rotation_recovery_20261203')
ROOT=HERE
while ROOT!=ROOT.parent and not (ROOT/'n1').is_dir(): ROOT=ROOT.parent
WORK=HERE.parent
PINS=[
('actual_reflected_strip_moments.md','cf11ba11c3c2b4897555913fa5e36de0b4096aee',[HERE/'actual_reflected_strip_moments.md',ROOT/SCOPE/'actual_reflected_strip_moments.md',WORK/'r94_research/actual_reflected_strip_moments.md']),
('compressed_gibbs_heatbath.md','69cec95f49d52927e6a12e564e7cd27e2de68d43',[HERE/'compressed_gibbs_heatbath.md',ROOT/SCOPE/'compressed_gibbs_heatbath.md',WORK/'r135_leads/replay_repo'/SCOPE/'compressed_gibbs_heatbath.md']),
('center_quotient_covariant_transport.md','cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9',[HERE/'center_quotient_covariant_transport.md',ROOT/SCOPE/'center_quotient_covariant_transport.md',WORK/'r135_leads/replay_repo'/SCOPE/'center_quotient_covariant_transport.md']),
('collective134.md','97ad7d945335f44be0571344c4142ff9559f9e96',[HERE/'collective134.md',ROOT/SCOPE/'collective134.md',WORK/'r135_leads/replay_repo'/SCOPE/'collective134.md']),
('source_transfer_theorem.md','75324f1cb1179284b54652d2eb2dc8f16e2087a5',[ROOT/'archive/dormant_routes/native_25_26/stage25_20261124/source_transfer_theorem.md',ROOT/'n1/research/stage25_20261124/source_transfer_theorem.md',ROOT/'n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md',WORK/'r128_leads/flat_replay/source_transfer_theorem.md']),
('critical_mass_all_ap_reflection.md','be98d82487246de323997d672db2f502a037ea08',[HERE/'source_pin_all_ap_reflection_be98.md',ROOT/'n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_all_ap_reflection.md',WORK/'r131_leads/historical/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_all_ap_reflection.md']),
]
def blob(p):
 b=p.read_bytes()
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for f,h,paths in PINS:
 assert any(p.is_file() and blob(p)==h for p in paths), f
ONE=(Q(1),Q(0),Q(0),Q(0))
Q8=tuple(tuple(Q(s if i==j else 0) for i in range(4)) for j in range(4) for s in (1,-1))
V=Q8+((Q(3,5),Q(4,5),Q(0),Q(0)),(Q(1,2),Q(-1,2),Q(1,2),Q(1,2)))
def conj(a):return (a[0],-a[1],-a[2],-a[3])
def mul(a,b):
 w,x,y,z=a;p,q,r,s=b
 return (w*p-x*q-y*r-z*s,w*q+x*p+y*s-z*r,w*r-x*s+y*p+z*q,w*s+x*r-y*q+z*p)
def prodq(xs):
 h=ONE
 for x in xs: h=mul(h,x)
 return h
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def norm2(a):return dot(a,a)
count_q=count_dot=0
for i,j,k,l in product(range(len(V)),repeat=4):
 a,b,g,h=V[i],V[j],V[k],V[l]
 ta=mul(mul(g,a),conj(h)); tb=mul(mul(g,b),conj(h))
 assert norm2(sub(a,b))==norm2(sub(ta,tb))==2*(1-mul(a,conj(b))[0])
 count_q+=1
 # Shared central endpoint, not separately transported gauges for the two halves.
 c=V[(i+2*j+3*k+l)%len(V)];tc=mul(mul(g,c),conj(h))
 assert dot(sub(a,c),sub(b,c))==dot(sub(ta,tc),sub(tb,tc))
 assert norm2(sub(a,b))==norm2(sub(a,c))+norm2(sub(b,c))-2*dot(sub(a,c),sub(b,c))
 count_dot+=1
# Exact 4-step reflected sewing with an endpoint-dependent real coefficient.
# Arbitrary 4x4 symmetric positive kernels T commute with the permutation swapping 0↔1,2↔3.
def transpose(A):return [list(c) for c in zip(*A)]
def mm(A,B):return [[dot(row,col) for col in zip(*B)] for row in A]
def madd(A,B):return [[x+y for x,y in zip(r,s)] for r,s in zip(A,B)]
def trace(A):return sum(A[i][i] for i in range(len(A)))
I=[[Q(i==j) for j in range(4)] for i in range(4)]
G=[[Q(i==(j^1)) for j in range(4)] for i in range(4)]
P=[[x/2 for x in r] for r in madd(I,G)]
assert mm(P,P)==P and transpose(P)==P
count_sew=0
for s in range(1,25):
 B=[[Q(((i+1)*(j+2)+s)%7-3,5) for j in range(4)] for i in range(4)]
 B=madd(B,mm(mm(G,B),G))
 T=madd(mm(B,transpose(B)),I)
 assert mm(P,T)==mm(T,P) and T==transpose(T)
 f=[[Q(((j+1)*(i+3)+s)%11-5,7) for j in range(4)] for i in range(4)]
 A=[[sum(T[y][z]*T[z][x]*f[x][z] for z in range(4)) for x in range(4)] for y in range(4)]
 path=sum(P[u][v]*T[v][z]*T[z][x]*f[x][z]*T[x][w]*T[w][u]*f[x][w] for u,v,z,x,w in product(range(4),repeat=5))
 tr=trace(mm(P,mm(A,transpose(A))))
 PA=mm(P,A)
 assert path==tr==sum(x*x for row in PA for x in row)>=0
 count_sew+=1

# Noncommutative rooted tree word: moving one +axis step through later
# axis runs gives one width-one rectangle per nonempty later run, with
# actual conjugation by each new prefix.  No commutative loop replacement.
def step(p,a):
 p=list(p);p[a]+=1;return tuple(p)
def edge(p,a,seed):
 return V[(seed+sum((j+2)*(z+1)**2 for j,z in enumerate(p))*(a+3)+a*13)%len(V)]
def transport(start,word,seed):
 p=start;qs=[]
 for a in word:
  qs.append(edge(p,a,seed));p=step(p,a)
 return prodq(qs),p
count_tree=0
r=(0,0,0,0)
for x in product(range(3),repeat=4):
 for a in range(4):
  seed=(1+sum((j+1)*z*z for j,z in enumerate(x)))
  path=[j for j,d in enumerate(x) for _ in range(d)]
  U,y=transport(r,path,seed);assert y==x
  H=mul(U,edge(x,a,seed));word=path+[a];C=ONE;count=0;pos=len(word)-1
  for j in range(3,a,-1):
   d=x[j]
   if not d:continue
   idx=pos-d
   assert word[idx:idx+d]==[j]*d and word[idx+d]==a
   prefix=word[:idx];tail=word[idx+d+1:]
   A,p=transport(r,prefix,seed)
   B,z=transport(p,[j]*d+[a],seed);E,z1=transport(p,[a]+[j]*d,seed)
   assert z==z1
   Rj=mul(B,conj(E))
   C=mul(C,mul(mul(A,Rj),conj(A)))
   word=prefix+[a]+[j]*d+tail
   pos=idx
   count+=1
  K,y=transport(r,word,seed)
  assert y==step(x,a) and word==sorted(word)
  assert mul(H,conj(K))==C and count<=3
  count_tree+=1

# The cut count is ceil(N/L) of the N cyclic directed bonds (for L<N);
# each fixed link therefore has exactly this number of cut-producing shifts.
count_cut=0
for N in range(4,34):
 for L in range(1,N):
  endpoints={(j-1)%N for j in range(L,N,L)}|{N-1}
  assert len(endpoints)==(N+L-1)//L
  assert len(endpoints)*L<=2*N
  for e in range(N):
   assert sum((e-shift)%N in endpoints for shift in range(N))==len(endpoints)
   count_cut+=1
# Exact arithmetic of rounding the unconstrained optimizer for xL+y/L.
# m chosen as ceil sqrt(y/x) from rational x,y, x,y>0. Check
# xL+y/L <= x+2 sqrt(x y) by squaring only a positive difference.
count_opt=0
for p,q,r,s in product(range(1,8),repeat=4):
 x=Q(p,q);y=Q(r,s);z=y/x
 m=isqrt(z.numerator//z.denominator)
 if m*m<z:m+=1
 m=max(m,1)
 e=x*m+y/m-x
 if e>0:assert e*e<=4*x*y
 count_opt+=1
print('6 authenticated sources; exact finite checks:',count_q,'fundamental chord invariances,',count_dot,'central reflected dots,',count_sew,'projected open sewings,',count_tree,'noncommuting tree words,',count_cut,'periodic cut shift counts,',count_opt,'rounded optimizer guards')
