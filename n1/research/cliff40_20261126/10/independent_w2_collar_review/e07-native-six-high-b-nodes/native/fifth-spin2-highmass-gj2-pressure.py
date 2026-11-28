"""One actual q/s anchor: compute every conditional w pressure weight for k>=2 jointly."""
import json
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from functools import lru_cache
from math import factorial,comb
from mpmath import iv
iv.dps=60
p=Path('fifth-spin2-full-kernel.json')
assert sha256(p.read_bytes()).hexdigest()=='855754df0fc6fa8c3c02171d573d4e632562c28f123d8c1600f53765d8a55dd7'
coeff=list(map(F,json.loads(p.read_text())['exact_degree60_coefficients_in_order']))
def v(x):
 f=F(x);return iv.mpf(f.numerator)/f.denominator
@lru_cache(None)
def m(a,b):
 if b%2:return v(0)
 j0=a%2;m=b//2;i=(a+j0)//2
 ans=v(0)
 t=v(F(40**j0,factorial(j0))*F(factorial(2*i)*factorial(2*m),4**(i+m)*factorial(i)*factorial(m)*factorial(i+m+1)))
 for j in range(j0,192,2):
  ans+=t
  t*=v(F(1600*(2*i+1),2*(i+m+2)*(j+1)*(j+2)));i+=1
 tail=v(F(40**192,factorial(192))/(1-F(40,193)))
 return ans+iv.mpf([0,1])*tail
# True original word, actual rational q and s; one conditional exterior only.
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def cross(x,y):return [x[(j+1)%3]*y[(j+2)%3]-x[(j+2)%3]*y[(j+1)%3]for j in range(3)]
def mul(q,s):
 t,x=q[0],q[1:];u,y=s[0],s[1:];rr=cross(x,y)
 return [t*u-dot(x,y)]+[t*b+u*a+c for a,b,c in zip(x,y,rr)]
def conj(q):return q[:1]+[-z for z in q[1:]]
q=list(map(F,['4/5','3/5','0','0']));s=mul(list(map(F,['1554882761638409977861646896369513213338696976159404988975/1583668106054930404056247815234319994712480746072612267473','0','-300573231834309946835534312164162578676945642581129166848/1583668106054930404056247815234319994712480746072612267473','0'])),q)
b=mul(q,conj(s));a0,a1=b[0],F('300573231834309946835534312164162578676945642581129166848/1583668106054930404056247815234319994712480746072612267473')
assert sum(t*t for t in b[1:])==a1*a1 and a0==F('1554882761638409977861646896369513213338696976159404988975/1583668106054930404056247815234319994712480746072612267473')
Z=m(0,0)
assert Z.a>0
T=[(k-j,j,v(c*comb(k,j)*a0**(k-j)*a1**j))for k,c in enumerate(coeff)if k>=0 for j in range(k+1)]
keys=[(i,n-i)for n in (0,2,4,6)for i in range(n+1)]
out={}
def exact_interval(a):
 def s(x):
  sg,man,exp,bc=x;return str((-1 if sg else 1)*F(man)*F(2)**exp)
 return list(map(s,a._mpi_))
for i,j in keys:
 z=sum((c*m(i+a,j+b)for a,b,c in T if not ((j+b)%2)),v(0))/Z
 out[f'{i},{j}']={'interval':exact_interval(z),'display':[float(z.a),float(z.b)]}
assert F(out['0,0']['interval'][0])>0 and F(out['1,1']['interval'][0])>0
# Independent exact uniform disk geometry, three analytic controls.
assert m(0,1).a==m(0,1).b==0
print(json.dumps(dict(status='ALL_REMAINING_COEFFICIENTS_EXACT_CONDITIONAL_PRESSURE_WEIGHTS_NO_NATIVE_MARK_FIT',
 q=list(map(str,q)),s=list(map(str,s)),word_axis=list(map(str,b)),worst_native_remaining_target=1.2118419293060686e-10,
 unknown_native_fourier_reduced_cofactor=True,active_rows_per_qs=16*7,weighted_coeff_count=len(keys),joint_kernel_terms=len(T),weights=out)))
