from fractions import Fraction as F

def mul(a,b): return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b)) for row in a)
def diag(*x): return tuple(tuple(F(a if i==j else 0) for j,a in enumerate(x)) for i in range(len(x)))
def norm(a): return sum(x*x for row in a for x in row)
def check(v):
 hk=diag(1,F(1,4)); p=diag(1,0)
 x=mul(mul(hk,v),hk); xx=mul(x,x); t=mul(hk,xx)
 r=mul(v,t)
 z=norm(mul(hk,r))
 probe=norm(mul(mul(v,p),t))
 assert z==norm(mul(x,xx))
 return z,probe
def main():
 lo=check(diag(1,1))
 assert lo==(1+F(1,16)**6,1) and lo[0]>lo[1]
 v=((F(1),F(1,2)),(F(1,2),F(1)))
 hi=check(v)
 assert hi[0]==F(18495145,16777216) and hi[1]==F(85945,65536) and hi[0]<hi[1],hi
 # Three-state literal heat decomposition, third state is active link n=2.
 v=((F(2),F(1,3),F(1,5)),(F(1,3),F(2),0),(F(1,5),0,F(1)))
 he=diag(1,1,F(1,2)); hm=diag(1,F(1,4),1); hk=mul(he,hm)
 x=mul(mul(hk,v),hk); t=mul(hk,mul(x,x)); r=mul(v,t)
 e0=diag(1,1,0); e2=diag(0,0,1)
 z0=norm(mul(mul(hm,e0),r)); z2=norm(mul(mul(hm,e2),r))
 assert norm(mul(hk,r))==z0+F(1,4)*z2 and z2>0
 print('PASS full heat denominator, strict sector remainder, no-order controls',lo,hi)
if __name__=='__main__': main()
