"""Independent rational checks. python3 -I -B verify_shift_ref148.py [source dir]

Optional argument: directory at the immutable PR head containing the eight cited md files.
With no argument, searches the read-only R145 input snapshot, then local paper copies.
Not a proof of the Wilson estimate or of a slope-independent mass bound.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import comb, factorial
import hashlib, sys
repo=Path(__file__).resolve().parent.parent
places=[Path(sys.argv[1])] if len(sys.argv)>1 else [
 repo/'r145_lanes/input/n1/research/november_d06_rotation_recovery_20261203',
 repo/'r145_packet',repo/'r144_research']
pins={'terminal_comb145.md':'bc85aa9ca5daf630531bcaa7e7852ab9ce19909e',
 'killed_floor145.md':'d2e7853fa55f19446ecaae4f10c875db93f56736',
 'majority_filter144.md':'b09ad564b18290551eb7f5c71b4dab076d420d54',
 'ward_remaining144.md':'a5d5c39168f18c2c26eedb7a034864fe1b6e5e49',
 'ward141.md':'39ee8a6a75d999ead31524edeff52e23edb398d1',
 'ward_slow142.md':'101030f9bf6adcc7dce9a929df64f8cbfd9ba11a',
 'ward_radial143.md':'19968dcd04c41c5cb153ebab174f652e394b979c',
 'good_domain141.md':'bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0'}
for name,h in pins.items():
 b=next((p/name).read_bytes() for p in places if (p/name).is_file())
 assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
guard=0
for s in (3,7,16,63):
 for M in (2,3,41,127):
  for delta in (0,1,5,255,874):
   N=16*M*s+delta; d=N//(256*s); D=1+34*d
   assert (2*M+4*D)*s<=N
   for j in (0,1,2*D):
    t=(M+j)*s
    assert min(t,N-t)>=M*s
   guard+=1
# Complete literal signed folded coefficients of majority on 2 asymmetric AP arcs
def pm(k):
 m=2*k; a=[0]*(m+1)
 for j in range(k,m+1):
  for i in range(j+1): a[m-j+i]+=comb(m,j)*comb(j,i)*(-1)**i
 return a
def val(a,t):return sum(x*t**i for i,x in enumerate(a))
cnt=0
for k in (1,2,3,6,12):
 a=pm(k); m=2*k
 assert val(a,Q(1,2))>=Q(1,2)
 for M in (2,4,11):
  s=3; N=(2*M+4*m)*s+1 # K not integral
  for q in (Q(1,2),Q(3,4),Q(15,16)):
   t=q**s
   direct=sum(b*c*(q**((M+i+j)*s)+q**(N-(M+i+j)*s))
     for i,b in enumerate(a) for j,c in enumerate(a) if b*c)
   folded=q**(M*s)*val(a,t)**2+q**(N-M*s)*val(a,1/t)**2
   assert direct==folded and 0<=folded<=32*q**(M*s)*(1-t)**2; cnt+=1
# Exact product lower estimate, using e<3: real a_i>=4i²/K² cofinally; K may not be integral.
nf=0
for d in (1,2,8,16,37,111):
 for K in (Q(256*d),Q(512*d+511,2),Q(256*(d+1)*57-1,57)):
  exact=Q(4)**d*factorial(d)**2/K**(2*d)
  assert K//256==d and exact>=Q(1,768)**(2*d); nf+=1
# worst exponent of scaled error divided by W²B0, on W~N^-x
for x in (Q(1),Q(1,2)):
 e=Q(1,16); gam=Q(1,128)
 exps=[e-x+gam,e-Q(5,2)+2*x+gam,e-x-1+gam,e-x-13+gam]
 assert max(exps)<0
# Non-equivalence e^(6M) >= 2^(6M), kernel at t=1/2 grows as 2^(5M)/4 or more.
print(f'OK: {len(pins)} Wilson source pins, {guard} circular guards, {cnt} direct rational two-arc stencils, {nf} notch floors, 8 calendar exponent bounds.')
