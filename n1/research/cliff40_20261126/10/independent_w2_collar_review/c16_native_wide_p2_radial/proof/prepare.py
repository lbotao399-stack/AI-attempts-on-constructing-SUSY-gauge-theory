from fractions import Fraction as Q
from math import comb,factorial as f
from pathlib import Path
from hashlib import sha256
import csv,json
P=Path('ifleft74-p2bivar')
s=Path('ifleft74-tilt-tensor/verify.py').read_text()
exec(s[s.index('source='):s.index('R={}')])
def scale(a,c):return mul(a,(c,c))
def plus(seq):
 v=(Q(0),)*2
 for a in seq:v=add(v,a)
 return v
def mpoly(a,b):
 n,m=len(a)-1,len(b)-1
 return [sum(a[i]*b[k-i]*Q(comb(n,i)*comb(m,k-i),comb(n+m,k)) for i in range(max(0,k-m),min(n,k)+1)) for k in range(n+m+1)]
def mulk(a,b):return a[0]*b[0],a[0]*b[1]+a[1]*b[0]
def F(g):
 a=[Q(g)**j/Q(4**j*f(j)*f(j+1)) for j in range(25)]
 return sum(a),sum(2*j*x for j,x in enumerate(a))
def H(u):
 a=[Q(3*u)**j/f(j) for j in range(49)]
 t=(sum(a),sum(j*x for j,x in enumerate(a)))
 return mulk(mulk(t,F(10+6*u)),mulk(F(50+14*u),F(50+14*u)))
rad=[Q(10,9),Q(11,9),Q(13,9)];Dr=[Q(1)]
for _ in range(24):Dr=mpoly(Dr,rad)
Da=[sum(Q(comb(6,j)*comb(i,2*j),comb(12,2*j)) for j in range(i//2+1)) for i in range(13)]
L=('z','x','y','diag')
key=lambda i,j,k:f'{i}-{j}-{k}'
check=lambda a,b:common(a,b)
def p_eval(P,x,y,k):
 r=[Q(comb(48,i))*x**i*(1-x)**(48-i) for i in range(49)]
 a=[Q(comb(12,i))*y**i*(1-y)**(12-i) for i in range(13)]
 return [plus(scale(P[key(i,j,k)][s],r[i]*a[j]) for i in range(49) for j in range(13) if r[i]*a[j]) for s in range(6)]
def full_restore(tab,t,x,u):
 h,hk=H(u);q=(1+t*t)**24*(1+x*x)**6
 New=[scale(a,h/q) for a in tab]
 for i in (1,3,5):New[i]=add(New[i],scale(tab[i-1],hk/q))
 return New
def dd(x,upper):
 D=10**32;q=x*D;c=-((-q.numerator)//q.denominator) if upper else q.numerator//q.denominator
 s='-' if c<0 else '';a,b=divmod(abs(c),D)
 return f'{s}{a}.{b:032}'
Qscale=Q(10**78);W={}
for side in (0,1):
 A,B=[rd(P/f'raw{side}-{n}.csv',side) for n in (125,131)]
 assert len(A)==len(B)==49*13*4 and set(A)==set(B)
 A={k:[common(a,b) for a,b in zip(A[k],B[k])] for k in A}
 # Reverse contraction recovers prior forward raw center and all four source axes.
 u=Q(-3,5);tr=Q(1,2);ta=Q(1)
 for n in (125,131):
  old=rd(Path(f'ifleft74-tilt-tensor/raw0-{n}.csv'),0)
  for k in L:
   new=full_restore(p_eval(A,Q(1,2),ta,k),tr,ta,u)
   for x,y in zip(new,old[k]):common(x,y)
 ru=[]
 for i in range(49):
  for j in range(13):
   z=A[key(i,j,'z')][0];kk=A[key(i,j,'z')][1]
   for k in L:
    z=common(z,A[key(i,j,k)][0]);kk=common(kk,A[key(i,j,k)][1])
   for k in L:A[key(i,j,k)][:2]=z,kk
   ru.append(div(z,(Dr[i]*Da[j]*Qscale,)*2))
 low=min(x[0] for x in ru);hi=max(x[1] for x in ru)
 assert low>0
 lines=[]
 for k in L:
  for q in range(6):
   for i in range(49):
    for j in range(13):
     x,y=pad(div(A[key(i,j,k)][q],(Qscale,Qscale)),Q('1.01e-9')*hi*Dr[i]*Da[j])
     lines.append(f'{dd(x,False)} {dd(y,True)}')
 (P/f'gate{side}.txt').write_text('\n'.join(lines)+'\n')
 W[str(side)]=[float(low),float(hi)]
w=dict(raw_volatile_profile_removed=True,finite_unit_scale='1e78',live_partition_hulls=W,
 center_forward_all_6_compartments=True,all_coefficient_overlap_125_131=True,
 shas={str(P/f):sha256((P/f).read_bytes()).hexdigest() for f in ('run.cpp','raw0-125.csv','raw0-131.csv','raw1-125.csv','raw1-131.csv','gate0.txt','gate1.txt')})
(P/'prepared.json').write_text(json.dumps(w,indent=2)+'\n')
print(w)
