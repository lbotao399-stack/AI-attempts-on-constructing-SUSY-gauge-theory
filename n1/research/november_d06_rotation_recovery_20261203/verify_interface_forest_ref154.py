"""Independent finite checks only. Run python3 -I -B FILE pinned-scope."""
from pathlib import Path
import sys, hashlib
from itertools import permutations,product
from collections import deque,Counter
from fractions import Fraction as F
pins={'actual_rectangle_scalar_comparison.md':'97e38095f5fa689a67004e551421ca3c2316e42f',
      'patch_exchange153.md':'8e71962031e089760c9cbe64275a8aa2807d431c',
      'adjoint_annuli153.md':'992c4b16b3f5bd741cbf2dfab8d732aa2d8a4a05',
      'center_quotient_covariant_transport.md':'cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9'}
d=Path(sys.argv[1])
for f,pin in pins.items():
 s=(d/f).read_bytes()
 assert hashlib.sha1(b'blob '+str(len(s)).encode()+b'\0'+s).hexdigest()==pin
G=list(permutations(range(3)));one=G[0]
def g(*a):
 w=one
 for z in a:w=tuple(w[j] for j in z)
 return w
def inv(w):return tuple(w.index(i) for i in range(3))
# S3 embeds as the orientation-preserving dihedral rotations in SO(3).
bad=lambda v:v!=one and g(v,v)==one
assert sum(map(bad,G))==3
fac=lambda h,j:g(G[1],h,G[3],inv(j),G[4])
counts=Counter((bad(fac(h,j)),bad(fac(k,m))) for h,j,k,m in product(G,repeat=4))
assert counts=={(i,j):324 for i,j in product((False,True),repeat=2)}

def plus(p,i):return tuple(x+(k==i) for k,x in enumerate(p))
def axial(c,p):return sum(([i]*(p[i]-c[i]) for i in range(3)),[])
n=6;l=3;vs=list(product(range(n),repeat=3));idx=lambda x:x[0]*n*n+x[1]*n+x[2]
edges=[(x,i) for x in vs for i in range(3) if x[i]+1<n]
A={(x,i):G[(idx(x)*(3+i)+idx(plus(x,i))//4+i)%6] for x,i in edges}
B={(x,i):G[(idx(x)*(2+i)+idx(plus(x,i))//5+2*i)%6] for x,i in edges}
def tr(f,x,word):
 h=one
 for i in word:h=g(h,f[x,i]);x=plus(x,i)
 return h
parent={v:v for v in vs}
def find(x):
 while parent[x]!=x:
  parent[x]=parent[parent[x]];x=parent[x]
 return x
tree=[]
def join(x,i):
 y=plus(x,i);a=find(x);b=find(y)
 if a==b:return
 parent[a]=b;tree.append((x,i))
cell=lambda x:tuple(u//l*l for u in x)
for x,i in edges:
 y=plus(x,i)
 if cell(x)==cell(y) and all(x[j]==cell(x)[j] for j in range(i+1,3)):join(x,i)
assert len(tree)==len(vs)-(n//l)**3
initial=len(tree)
for x,i in edges:join(x,i)
assert len(tree)==len(vs)-1 and len(tree)-initial==(n//l)**3-1
adj={v:[] for v in vs}
for x,i in tree:
 y=plus(x,i);a=A[x,i];b=B[x,i]
 adj[x].append((y,a,b));adj[y].append((x,inv(a),inv(b)))
queue=deque([vs[0]]);h={vs[0]:G[3]}
while queue:
 x=queue.popleft()
 for y,a,b in adj[x]:
  if y not in h:h[y]=g(inv(a),h[x],b);queue.append(y)
assert len(h)==len(vs)
for x,i in tree:assert g(h[x],B[x,i],inv(h[plus(x,i)]))==A[x,i]
loopcount=0;stripcount=0
for x,i in edges:
 y=plus(x,i);c=cell(x)
 if cell(y)!=c:continue
 def checkrect(f):
  prefix=axial(c,x)+[i];full=tr(f,c,prefix);strip=one;nstrip=0
  # Bubble the extra increment through entire later coordinate runs, not individual steps.
  for j in reversed(range(i+1,3)):
   nrun=x[j]-c[j]
   if not nrun:continue
   pos=prefix.index(i,len(prefix)-1-sum(x[k]-c[k] for k in range(j+1,3)))
   assert prefix[pos-nrun:pos]==[j]*nrun
   pre=prefix[:pos-nrun];site=tuple(c[k]+pre.count(k) for k in range(3))
   ap=tr(f,c,pre);rect=g(tr(f,site,[j]*nrun+[i]),inv(tr(f,site,[i]+[j]*nrun)))
   strip=g(strip,ap,rect,inv(ap));prefix[pos-nrun:pos+1]=[i]+[j]*nrun;nstrip+=1
  assert prefix==axial(c,y) and g(full,inv(tr(f,c,prefix)))==strip and nstrip<=2
  return strip,nstrip
 ha,na=checkrect(A);hb,nb=checkrect(B);assert na==nb
 ax=tr(A,c,axial(c,x));ay=tr(A,c,axial(c,y))
 assert g(ax,h[x],B[x,i],inv(h[y]),inv(ay))==g(h[c],hb,inv(h[c]))
 loopcount+=1;stripcount+=na+nb
# Selection by alternating pairs of full cells along one tangential dimension.
for k in range(2,15):
 pairs=[((i,j,h0),(i+1,j,h0)) for i in range(0,k-1,2) for j,h0 in product(range(k),repeat=2)]
 vertices=[x for pair in pairs for x in pair]
 assert len(set(vertices))==len(vertices) and len(pairs)==(k//2)*k*k and len(pairs)>=k**3//3
# Finite noncommuting endpoint multiplication has no dependence on individual charged norms.
spectral=0
for N in range(4,15):
 t=[F(1,2),F(4,3),F(2)];v=[F(1,4),F(3,2),F(9,4)]
 w=[[F(1+i+2*k,17) for k in range(3)] for i in range(3)]
 W=lambda n:sum(w[i][k]*t[i]**(N-n)*v[k]**n for i,k in product(range(3),repeat=2))
 for j in range(1,N-1):
  dd=sum(w[i][k]*t[i]**(N-j-1)*v[k]**(j-1)*(t[i]-v[k])**2 for i,k in product(range(3),repeat=2))
  assert W(j+1)-2*W(j)+W(j-1)==dd>=0 and W(j)>=W(0)+j*(W(1)-W(0))
  spectral+=1
print(f"PASS {len(pins)} source pins; 1296 two-pair Haar frame fixtures; {len(tree)} globally aligned edges; {loopcount} internal 2-strip identities, {stripcount} nontrivial strip factors; 13 matchings; {spectral} positive thermal second differences. No Wilson probability simulation or continuum proof.")
