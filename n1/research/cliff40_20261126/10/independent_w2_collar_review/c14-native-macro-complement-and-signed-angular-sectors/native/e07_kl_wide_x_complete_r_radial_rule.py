from fractions import Fraction as F
from math import factorial
import json
from pathlib import Path
from mpmath import iv,mp
iv.dps=55;mp.dps=65
N=24 ; s=F('1e-6'); k=F('96e-6')
B=[F(1)];A=[F((-1)**j)*k**j/factorial(j) for j in range(N+1)]
for j in range(1,N+1):B.append(B[-1]*(F(1,2)-j+1)*(-s)/j)
err=2*(s**(N+1)/(1-s)+ k**(N+1)/factorial(N+1)/(1-k/F(N+2)))
def f(a):
 a=F(a);return iv.mpf(a.numerator)/a.denominator
def enc(lo,hi):return iv.mpf([f(lo).a,f(hi).b])
mom=[]
for p in range(7):
 val=sum(a*b*F(2,2*(i+j+p)+3) for i,a in enumerate(A)for j,b in enumerate(B))
 mom.append(enc(val-err,val+err))
M=[v/mom[0]for v in mom]
V=iv.lu_solve(iv.matrix([[M[i+j]for j in range(3)]for i in range(3)]),iv.matrix([-M[i+3]for i in range(3)]))
poly=[iv.mpf(1),V[2],V[1],V[0]]
mid=lambda x:mp.fsum(mp.make_mpf(n)for n in x._mpi_)/2
xs=mp.polyroots([mid(a)for a in poly],maxsteps=400,error=False)
pred=lambda v:((v+poly[1])*v+poly[2])*v+poly[3]
T=[]
for x in xs:
 l=iv.mpf(mp.nstr(x-mp.mpf('1e-44'),65))
 r=iv.mpf(mp.nstr(x+mp.mpf('1e-44'),65))
 pl=pred(l);pr=pred(r)
 assert pl.a>0>pr.b or pl.b<0<pr.a
 T.append(iv.mpf([l.a,r.b]))
W=iv.lu_solve(iv.matrix([[v**j for v in T]for j in range(3)]),iv.matrix(M[:3]))
assert all(v.a>0 for v in W)
for j in range(6):
 c=sum(v**j*w for v,w in zip(T,W))-M[j]
 assert c.a<=0<=c.b
# Bernstein/Lagrange integration also uses the actual p Wilson/Haar moments.
# When Q is affine in cos², normalized expectation of a·Q uses
# a=sin²θ cosθ, θ defined from cosθ=1-2e-6*u.
Y=F('2e-6')
base=[F(0),2*Y,-3*Y**2,Y**3]
sq=[F(1),-2*Y,Y*Y]
pa=sum(f(v)*M[j]for j,v in enumerate(base))
paz=sum(f(v*w)*M[i+j]for i,v in enumerate(base)for j,w in enumerate(sq))
out=dict(scope='actual r radial native six-face Wilson, true Haar sin²θ and exact 3-node degree5; same p radial moments',nodes=[t._mpi_ for t in T],weights=[w._mpi_ for w in W],p_a=pa._mpi_,p_ax=paz._mpi_)
Path('e07_kl_wide_x_complete_r_radial_rule.json').write_text(json.dumps(out)+'\n')
print('true radial scheme',[(float(t.a),float(w.a))for t,w in zip(T,W)],'Pa',float(pa.a), 'Pax',float(paz.a))
