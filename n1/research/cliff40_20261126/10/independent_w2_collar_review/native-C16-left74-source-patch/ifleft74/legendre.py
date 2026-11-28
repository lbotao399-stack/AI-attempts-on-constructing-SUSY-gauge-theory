from decimal import Decimal as D,getcontext
from fractions import Fraction as Q
from pathlib import Path
from math import cos,pi
getcontext().prec=100
def p(x,n):
 a,b=1,x
 for j in range(1,n):a,b=b,((2*j+1)*x*b-j*a)/(j+1)
 return a,b
N=41; lines=[]
for i in range(1,N+1):
 x=D(str(cos(pi*(i-.25)/(N+.5))))
 for t in range(12):
  a,b=p(x,N); y=b*(1-x*x)/(N*(a-x*b)); x-=y
  if abs(y)<D('1e-94'):break
 eps=D('1e-65');lo=x-eps;hi=x+eps
 assert p(Q(lo),N)[1]*p(Q(hi),N)[1]<0
 t=N*(a-x*b)/(1-x*x); a,b=p(x,N); t=N*(a-x*b)/(1-x*x)
 w=1/((1-x*x)*t*t)
 # Markov bound |P''|<=N^4; |x|<.999, |P'|>1 here. Thus |w'|<1e15.
 assert abs(x)<D('.999') and abs(t)>D(1)
 pad=D('1e-48')
 lines.append((lo,hi,w-pad,w+pad))
assert all(lines[i][0]>lines[i+1][1] for i in range(N-1))
assert abs(sum((w+W)/2 for a,b,w,W in lines)-1)<D('1e-88')
Path('ifleft74/t41.txt').write_text(str(N)+'\n'+'\n'.join(' '.join(map(str,z)) for z in lines)+'\n')
