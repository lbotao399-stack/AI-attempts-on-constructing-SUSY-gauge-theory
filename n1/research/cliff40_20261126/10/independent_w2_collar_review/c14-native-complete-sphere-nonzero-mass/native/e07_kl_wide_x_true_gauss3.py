from pathlib import Path
from math import comb,factorial
from fractions import Fraction as F
from mpmath import iv,mp
import json
iv.dps=56;mp.dps=72
N=260
err=F(48**(N+1),factorial(N+1))/(1-F(48,N+2))
def direct(a):
 a=F(a);return iv.mpf(a.numerator)/a.denominator
a=lambda k:F(comb(k,k//2),4**(k//2)*(k//2+1)) if k%2==0 else F(0)
M=[sum(a(k+j)*F(48**k,factorial(k)) for k in range(N+1))for j in range(6)]
bound=[iv.mpf([direct(m-err).a,direct(m+err).b]) for m in M]
M=[m/bound[0]for m in bound]
V=iv.lu_solve(iv.matrix([[M[i+j]for j in range(3)]for i in range(3)]),iv.matrix([-M[i+3]for i in range(3)]))
C=[iv.mpf(1),V[2],V[1],V[0]]
mid=lambda x:mp.fsum(mp.make_mpf(n)for n in x._mpi_)/2
t=mp.polyroots([mid(x)for x in C],maxsteps=500,error=False)
poly=lambda x:((x+C[1])*x+C[2])*x+C[3]
T=[]
for x in t:
 l=iv.mpf(mp.nstr(x-mp.mpf('1e-41'),70)); r=iv.mpf(mp.nstr(x+mp.mpf('1e-41'),70))
 a,b=poly(l),poly(r)
 assert a.a>0>b.b or a.b<0<b.a
 T.append(iv.mpf([l.a,r.b]))
W=iv.lu_solve(iv.matrix([[x**i for x in T]for i in range(3)]),iv.matrix(M[:3]))
assert all(w.a>0 for w in W) and all(iv.mpf('.854')<x.a<x.b<1 for x in T)
for j in range(6):
 z=sum(w*x**j for w,x in zip(W,T))-M[j];assert z.a<=0<=z.b
print('true positive degree-5 x tilt',[(float(x.a),float(w.a))for x,w in zip(T,W)])
Path('e07_kl_wide_x_true_gauss3.json').write_text(json.dumps(dict(scope='true complete x radial exp48(x0−1), degree5, rigorous normalized positive Gauss',nodes=[x._mpi_ for x in T],weights=[w._mpi_ for w in W]))+'\n')
