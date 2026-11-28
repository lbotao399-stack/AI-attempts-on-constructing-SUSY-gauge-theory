from fractions import Fraction as Q
from pathlib import Path
from math import comb,factorial as fac
from hashlib import sha256
import csv,json,sys
P=Path('ifleft74-loop2/gaps'); C=Path('ifleft74-loop2/continuum')
s=(C/'prepare-curve.py').read_text()
exec(s[s.index('v=Path('):s.index('L=')])
s=Path('ifleft74-p2bivar/prepare.py').read_text()
exec(s[s.index('def H('):s.index('rad=')].replace('f(', 'fac('))
L=('z','x','y','diag'); side=int(sys.argv[1]); assert side in (0,1)
def key(i,j,k):return f'{i}-{j}-{k}'
def side_map(n):
 raw=rd(P/f'a0-{n}.csv',0)
 if side==0:return raw
 # p2 stereographic direction x=2*t/(1+t^2), z=(1-t^2)/(1+t^2).
 # South = t^12 * P(1/t) in the exactly same unnormalized angle polynomial.
 return {key(i,j,k):[plus([sc(raw[key(i,a,k)][u],Q((-1)**(12-a)*comb(12-j,a-j))) for a in range(j,13)]) for u in range(6)] for i in range(145) for j in range(13) for k in L}
X,Y=[side_map(n) for n in (145,151)]
assert set(X)==set(Y)=={key(i,j,k) for i in range(145) for j in range(13) for k in L}
A={k:[common(x,y) for x,y in zip(X[k],Y[k])] for k in X}
def addscale(row,H,d):
 h,hk=H; z=[sc(x,h/d) for x in row]
 for j in (1,3,5): z[j]=add(z[j],sc(row[j-1],hk/d))
 return z
# Recovery perpendicular involves *every p1 polynomial coefficient*.
R=rd(C/'curve145.csv',0)
for i in range(145):
 for k in L:
  for x,y in zip(A[key(i,12,k)],R[f'{i}-{k}']):common(sc(x,Q(1,64)),y)
# Recovery on independent joint p2 bank at p1=+.6 includes *every angular coefficient*.
U=rd(C/f'raw{side}-145.csv',side)
HH=H(Q(-3,5))
h1=mulk((sum((Q(9,5)**j/fac(j) for j in range(49))),sum((j*Q(9,5)**j/fac(j) for j in range(49)))),F(Q(292,5)))
w=[Q(comb(48,j),2**48) for j in range(49)]
for i in range(13):
 for k in L:
  row=[plus([sc(U[key(j,i,k)][a],w[j]) for j in range(49)]) for a in range(6)]
  z=addscale(row,HH,Q(5,4)**24)
  v=addscale(A[key(144,i,k)],h1,Q(5)**72)
  for x,y in zip(z,v):common(x,y)
Dr=[Q(1)]
for _ in range(72):Dr=mpoly(Dr,[Q(5,4),Q(2),Q(5)])
Da=[sum(Q(comb(6,j)*comb(i,2*j),comb(12,2*j)) for j in range(i//2+1)) for i in range(13)]
Q0=Q(10**90);norm=[]
for i in range(145):
 for j in range(13):
  Z,K=A[key(i,j,'z')][:2]
  for k in L:Z=common(Z,A[key(i,j,k)][0]);K=common(K,A[key(i,j,k)][1])
  for k in L:A[key(i,j,k)][:2]=Z,K
  f=Q0*Dr[i]*Da[j]
  norm.append(div(Z,(f,f)))
lo=min(x[0] for x in norm);hi=max(x[1] for x in norm)
assert lo>0
rec=[]
for k in L:
 for q in range(6):
  for i in range(145):
   for j in range(13):
    v=pad(div(A[key(i,j,k)][q],(Q0,Q0)),Q('1.01e-9')*hi*Dr[i]*Da[j])
    rec.append(f'{dd(v[0],False)} {dd(v[1],True)}')
(P/f'gate{side}.txt').write_text('\n'.join(rec)+'\n')
print('side',side,'both radial orders, all 145 horizontal and all 13 vertical native controls overlap; raw scaled hull',float(lo),float(hi))
