from fractions import Fraction as F
from itertools import product,combinations
from hashlib import sha256
from pathlib import Path
import json
assert sha256(Path("field.json").read_bytes()).hexdigest()=="79931a0f6a2505954fead58964dd8d71c76970bd995c21d0d98fb1bdf9f07126"
assert sha256(Path("absolute.out").read_bytes()).hexdigest()=="9701c859f47a309ea0e3549825dd518494b1c48a6fa8d4432a304b85c14c20d3"
N=18; V=N**4; Vs=N**3; Nd=12*V; h=F(1,64);delta=F(1,2**65)
I=(F(1),F(0),F(0),F(0)); o=(0,0,0,0)
s=F(1,10**6); d=F(1,10**7)
W={}
def f(x):return 1 if x==1 else -1 if x==N-1 else 0
def g(x):return 1 if x==0 else -1 if x==N-1 else 0
for t,x,y,z in product(range(N),repeat=4):
 a=f(x)*g(y)*f(z)
 if a: W[(t,x,y,z),2]=((1-d*d)/(1+d*d),0,0,2*a*d/(1+d*d))
W[o,0]=(0,1,0,0)
W[(0,1,0,0),0]=(-(1-s*s)/(1+s*s),0,0,2*s/(1+s*s))
for x in [(0,0,1,0),(0,0,0,1)]:W[x,0]=(-1,0,0,0)
assert len(W)==148 and all(sum(y*y for y in q)==1 for q in W.values())
def add(x,j,n=1):
 y=list(x);y[j]=(y[j]+n)%N;return tuple(y)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def U(x,i):return W.get((x,i),I)
# Explicit rooted spanning tree, count plus graph connectivity verified using
# native t=1..17->0 links, then spatial z/y/x links on t=0; tree doesn't move anchor.
def tree(x,i):
 t,a,b,c=x
 return (i==0 and t!=0) or (t==0 and ((i==3 and c!=N-1) or (i==2 and c==0 and b!=N-1) or (i==1 and c==b==0 and a!=N-1)))
E=[(x,i) for x in product(range(N),repeat=4) for i in range(4) if tree(x,i)]
assert len(E)==V-1 and all(w not in W for w in E)
from collections import defaultdict
graph=defaultdict(list)
for x,i in E:
 y=add(x,i);graph[x].append(y);graph[y].append(x)
seen={o};stack=[o]
while stack:
 for y in graph[stack.pop()]:
  if y not in seen:seen.add(y);stack.append(y)
assert len(seen)==V
pl=set()
for x,i in W:
 for j in range(4):
  if j==i:continue
  k,l=sorted((i,j))
  pl.add((x,k,l));pl.add((add(x,j,-1),k,l))
A=F(0); counted=0
for x,i,j in pl:
 p=mul(mul(mul(U(x,i),U(add(x,i),j)),inv(U(add(x,j),i))),inv(U(x,j)))
 A+=8*(1-p[0]);counted+=p!=I
assert 0<A<1000
def polyakov(x):
 q=I
 for t in range(N):q=mul(q,U((t,*x),0))
 return q
assert polyakov((0,0,0))[0]==0
assert min(abs(polyakov(x)[0]) for x in product(range(N),repeat=3) if x!=(0,0,0))>F('.9999')
assert N*delta<h and F('.9999')-N*delta>h
# Anchor true inverse <83 from original weak single link prior plus actual tiny spatial/neighbor.
base_inv=F(6)+F(72)/F('.968')
assert base_inv/(1-base_inv*(4*s+8*d))<83
# Every directed Wilson hop shift changes by ≤2 delta; original native four forward/back.
Derr=16*delta
assert 83/(1-83*Derr)<200
e=200*Derr
pferr=F(Nd,2)*e/(1-e)
assert pferr<F('5.5e-11')
Serr=8*6*V*4*delta
assert Serr<F('6e-13')
# Norm of native source at anchor from MARK.md <1e-8; perturb row by 48δ.
sites={z for x,i,j in pl if i>0 and x[0]==0
 for z in (x,add(x,i),add(x,j),add(add(x,i),j))}
def cl(x,i,j):
 st=[(i,1),(j,1),(i,-1),(j,-1)]; out=[0,0,0]
 for z in range(4):
  y=x;v=I
  for k,l in st[z:]+st[:z]:
   if l==1:v=mul(v,U(y,k));y=add(y,k)
   else:y=add(y,k,-1);v=mul(v,inv(U(y,k)))
  assert y==x
  for q in range(3):out[q]+=v[q+1]/2
 return out
src_sq=sum(g*g for x in sites for i,j in combinations((1,2,3),2) for g in cl(x,i,j))/Vs
B=F('1e-8');dd=48*delta
assert src_sq<B*B and src_sq/(28*8**6)>F('1.12131e-23')
me=200*(2*B*dd+dd*dd)+(200**2)*Derr*B*B
mmin=F('1.12131e-23')
assert me<F('5.21e-24') and mmin-me> F(1,2**78)
M=4*V-len(E)
assert M==314929
# θ≥δ, normalized S^3 angle dH=(2/π)sin²θdθ; sinθ≥.99θ for θ≤δ.
assert F(2)*(F(99,100)**2)/12>F(1,8)  # π<4 → 2*.99²/(3π) lower.
bits=(3*65+3)*M
assert bits==62_355_942
abs_log_low=F("879984.99980843915798")
assert abs_log_low-pferr-A-Serr>878000
unorm_bits=bits+78-878000  # e^878000 > 2^878000.
norm_bits=unorm_bits+24*V # full positive Z <= sup |Pf| <12^(6V)<2^(24V).
print(json.dumps(dict(native_absolute_weak_recipe_sha256=sha256(Path('field.json').read_bytes()).hexdigest(),chart_actual_volume=V,tree_edges=len(E),offtree_haar_coordinates=M,chord_radius=str(delta),chart_haar_mass_strict_lower='2^-'+str(bits),actual_modified_links=len(W),native_Wilson_nontrivial_plaquettes=counted,actual_center_Wilson_action=float(A),exact_Wilson_action_fraction=str(A),true_pf_log_variation_upper=float(pferr),true_Wilson_action_variation_upper=float(Serr),source_mark_error_upper=float(me),weak_mask_preserved_on_all_chart=True,strict_normalized_chart_contribution_lower='2^-'+str(norm_bits),strict_unnormalized_chart_contribution_lower='2^-'+str(unorm_bits),ambient_trace_claim=False),indent=2))
