from fractions import Fraction as Q
from math import factorial as F
from native48_rational_gram_api import plus,times,div,box,neg
from native48_polymer import nb,edge,neighbors
from native48_nonflat import qsign
from native48_pilot import R
import json
def scale(v,s):return times(v,(s,s))
A=24; N=12
def coeff(n,d):
 sm=sum(Q((n+2*j)**d,2**(n+2*j)*F(j)*F(n+j+1)) for j in range(A))
 t=Q((n+2*A)**d,2**(n+2*A)*F(A)*F(n+A+1))
 return sm,sm+2*t
def tr(c):
 U=[Q(1),2*c]
 for i in range(1,N):U.append(2*c*U[-1]-U[-2])
 h=(Q(),Q());j=h
 for n,u in enumerate(U):
  w=(n+1)*u
  b=coeff(n,0);d=coeff(n,1);b2=times(b,b)
  h=plus(h,scale(times(b2,b),w))
  j=plus(j,scale(times(b2,d),3*w))
 N1=N+1
 B=Q(4,3*2**N1*F(N1+1))
 h=plus(h,box(Q(),2*(N1+1)**2*B**3))
 j=plus(j,box(Q(),6*(N1+1)**3*B**3))
 return dict(K=h,Kk=j,flow=div(j,h))
x=(4,5,5,3);y=nb(x,1,1)
a,b=nb(x,0,1),nb(y,0,1)
c,d=nb(x,2,1),nb(y,2,1)
e,f=nb(x,2,2),nb(y,2,2)
V={x,y,a,b,c,d,e,f}
E={edge(p,q)[0] for p in V for q in neighbors(p) if q in V}
marked=x+(1,)
assert len(E)==10 and {marked}==set(R[0])&E
sg=lambda u,v:qsign(*[edge(u,v)[0][:4],edge(u,v)[0][4],0,1])
assert all(sg(u,v)==1 for u,v in ((x,a),(y,b),(x,c),(y,d),(a,b),(c,e),(d,f)))
assert all(sg(u,v)==-1 for u,v in ((x,y),(c,d),(e,f)))
same=tr(Q(-1));swap=tr(Q(-7,25))
diff=plus(swap['flow'],neg(same['flow']))
assert Q(11481,100000)<diff[0]<=diff[1]<Q(11482,100000)
def fmt(v):
 if type(v)==tuple:return [fmt(x) for x in v]
 if type(v)==dict:return{k:fmt(x) for k,x in v.items()}
 if type(v)==list:return[fmt(x) for x in v]
 if type(v)==Q:return str(v)
 return v
print(json.dumps(fmt(dict(
 induced_edges=sorted(E),marked=marked,native_signed_edges=sorted([edge(u,v)[0] for u,v in ((x,y),(c,d),(e,f))]),
 same_gram=[Q(64,25)]*3,paired_aligned=same,paired_swapped=swap,flow_delta=diff)),indent=2))
