from fractions import Fraction as Q
from pathlib import Path
from math import prod
# Each harmonic polynomial has one shared positive normalization sqrt(q).
H=[(0,1,{(0,0,0):1}),
(1,3,{(1,0,0):1}),(1,3,{(0,1,0):1}),(1,3,{(0,0,1):1}),
(2,15,{(1,1,0):1}),(2,15,{(1,0,1):1}),(2,15,{(0,1,1):1}),
(2,Q(15,4),{(2,0,0):1,(0,2,0):-1}),(2,Q(5,4),{(0,0,2):3,(0,0,0):-1}),
(3,Q(7,4),{(0,0,3):5,(0,0,1):-3}),
(3,Q(21,8),{(1,0,2):5,(1,0,0):-1}),(3,Q(21,8),{(0,1,2):5,(0,1,0):-1}),
(3,Q(105,4),{(2,0,1):1,(0,2,1):-1}),(3,105,{(1,1,1):1}),
(3,Q(35,8),{(3,0,0):1,(1,2,0):-3}),(3,Q(35,8),{(2,1,0):3,(0,3,0):-1})]
df=lambda n:prod(range(1,n+1,2))
def m(q):
 if any(v%2 for v in q):return Q(0)
 return Q(prod(df(v-1) for v in q),df(sum(q)+1))
def bil(a,b,c):
 return sum(p*q*m(tuple(i+j+k for i,j,k in zip(u,v,c))) for u,p in a.items() for v,q in b.items())
def qi(q):return f'(I({Q(q).numerator})/I({Q(q).denominator}))'
lines=['constexpr int NH=16;','int LL[NH]={'+','.join(str(h) for h,_,_ in H)+'};','void tmat(I T[3][NH][NH]){']
T={}
for i,(l,r,a) in enumerate(H):
 for j,(d,q,b) in enumerate(H):
  assert bil(a,b,(0,0,0))== (1/Q(r) if i==j else 0)
  for ax in range(3):
   e=bil(a,b,tuple(int(k==ax) for k in range(3)))
   if e:
    assert abs(l-d)==1
    T[ax,i,j]=e;lines.append(f'T[{ax}][{i}][{j}]=root({qi(r*q)})*{qi(e)};')
lines += ['}', 'array<I,NH> harmonics(I x,I y,I z){','auto x2=sq(x),y2=sq(y),z2=sq(z);','return {'+
','.join(f'root({qi(r)})*('+'+'.join('I('+str(c)+')'+''.join('*'+v for v,e in zip(['x','y','z'],t) for _ in range(e)) for t,c in a.items())+')' for l,r,a in H)+'};','}']
Path('ifleft74-tilt-tensor/coeff.inc').write_text('\n'.join(lines)+'\n')
print('real orthonormal basis',len(H),'nonzero exact projected coordinate slots',len(T))
