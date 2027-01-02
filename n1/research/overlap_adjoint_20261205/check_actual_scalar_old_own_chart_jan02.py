from fractions import Fraction as F
from itertools import product
n=27
L=3
c=(L-1)//2
zero=(0,0,0,0)
g=(F(9999,10001),F(200,10001))
I=(F(1),F(0))
def add(x,y):return tuple((a+b)%n for a,b in zip(x,y))
def sub(x,y):return tuple((a-b)%n for a,b in zip(x,y))
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def inv(a):return (a[0],-a[1])
def native(x,i):return g if (x,i)==(zero,0) else I
def pc(cut,x,i): return native(sub(x,add(cut,(1,)*4)),i)
def fine(cut,x,i): return pc(cut,add(x,add(cut,(1-c,)*4)),i)
def coarse(cut,x,i):return pc(cut,add(x,add(cut,(1,)*4)),i)
def plaq(U,cut,x,i,j):
    ei=tuple(1 if k==i else 0 for k in range(4))
    ej=tuple(1 if k==j else 0 for k in range(4))
    return mul(mul(U(cut,x,i),U(cut,add(x,ei),j)),
               mul(inv(U(cut,add(x,ej),i)),inv(U(cut,x,j))))
for cut in product([0,1,13,26],repeat=4):
    for x in (zero,(n-1,)*4,(1,2,3,4)):
      for i in range(4):
        assert coarse(cut,x,i)==fine(cut,add(x,(c,)*4),i)
        assert coarse(cut,x,i)==native(x,i)
assert plaq(coarse,zero,zero,0,1)==g
assert plaq(pc,zero,zero,0,1)==I
assert g[1]**2==F(40000,100020001)
print('3072 exact old-own field/both chart identities plus translated-cut scalar counterexample PASS')
