import contextlib,io,json,sys,runpy
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
f=Path('broad-pf.py')
assert sha256(f.read_bytes()).hexdigest()=='3048c242aaff2774a8eb3d3239042f6684cc2791b63ba2a9e1729f836a06316c'
sys.argv=[str(f)]+sys.argv[1:]
with contextlib.redirect_stdout(io.StringIO()):b=runpy.run_path(str(f),run_name='__main__')
g=b['a']['c']['env'];plus,minus=g['plus'],g['minus']
q,s,r=map(int,g['src']);w=q;h=int(plus[w,1])
def product(q,v):
 a,b,c,d=q;x,y,z,t=v
 return (a*x-b*y-c*z-d*t,a*y+b*x+c*t-d*z,a*z-b*t+c*x+d*y,a*t+b*z-c*y+d*x)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
raw=(F(3,5),F(4,5),F(0),F(0)),(F(5,13),F(0),F(12,13),F(0)),(F(7,25),F(0),F(0),F(24,25)),(F(15,17),F(8,17),F(0),F(0)),(F(3,5),F(0),F(4,5),F(0))
A=dict(zip([(q,1),(s,1),(r,1),(w,0),(h,0)],raw))
assert all(sum(x*x for x in v)==1 for v in A.values())
W=F(0);special=[]
for u in range(1296):
 for d in range(4):
  for e in range(d+1,4):
   x=u;total=(F(1),F(0),F(0),F(0)); nodes=[]
   for j,k in [(d,1),(e,1),(d,-1),(e,-1)]:
    if k==1:loc=(x,j);x=int(plus[x,j])
    else:x=int(minus[x,j]);loc=(x,j)
    v=A.get(loc)
    if v is None:v=(F(int(g['defect'][loc[0],loc[1],0])),F(0),F(0),F(0))
    nodes.append((loc,k))
    total=product(total,v if k==1 else inv(v))
   assert x==u
   if set(a for a,k in nodes)=={(q,1),(s,1),(w,0),(h,0)}:
    assert nodes==[((w,0),1),((s,1),1),((h,0),-1),((q,1),-1)]
    special.append(nodes)
   W+=1-total[0]
assert len(special)==1
q0,s0,r0,w0,h0=raw
v=product(product(inv(q0),w0),s0)
a=sum(x*y for x,y in zip(v,h0))
formula=F(45)-3*q0[0]-5*s0[0]-4*r0[0]-5*w0[0]-3*h0[0]-a
assert formula==W
print(json.dumps(dict(status='EXACT_NONCOMMUTING_FIFTH_SHARED_FACE_NATIVE_WILSON_WORD_CHECK',
 actual_native_word=special[0],exact_rational_full_7776_native_action=str(W),matching_formula_exact=str(formula),
 exponent_prefactor_unshifted=-360,actual_h_vector_field='8(3 e0+q^-1 w s)')))
