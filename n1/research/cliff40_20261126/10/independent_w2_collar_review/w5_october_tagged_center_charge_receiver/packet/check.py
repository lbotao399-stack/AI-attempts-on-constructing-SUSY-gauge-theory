from fractions import Fraction as F
from itertools import product
q=(F(3,5),F(4,5)); one=(F(1),F(0))
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scal(s,a):return tuple(s*x for x in a)
def inv(a):return (a[0],-a[1])
def s(n):return (-1)**(n//6) if n>=0 else (1 if (n//6)%2==0 else -1)
def U(n):return q if n%6 in (1,4,5) else inv(q)
def path(a,b,twist=False):
    if a>b:return inv(path(b,a,twist))
    p=one
    for n in range(a,b):
        p=mul(p,scal(s(n)*s(n+1),U(n)) if twist else U(n))
    return p
nc=0
for a,b,x in product((0,3,6,9),(-1,0,1),range(-6,7)):
    end=a+3+b*6
    h=path(a,a+x); k=path(end,end+x)
    C=mul(mul(h,path(a+x,end+x)),inv(k))
    Ct=mul(mul(path(a,a+x,True),path(a+x,end+x,True)),inv(path(end,end+x,True)))
    assert path(a,a+x,True)==scal(s(a)*s(a+x),h)
    assert Ct==scal(s(a)*s(end),C)
    assert mul(path(a,a+x,True),path(a+x,a,True))==one
    nc+=1
assert path(3,6,True)==scal(-1,path(3,6))
for wx,wy,i,j,k in product(range(16),range(16),range(4),range(4),range(4)):
    t=(wx if (i+k)%2 else 0)^(wy if (j+k)%2 else 0)
    if t:
        e=t&-t
        assert ((bool(e&wx)*i+bool(e&wy)*j+bool(e&(wx^wy))*k)%2)==1
print(f"PASS {nc} exact cover seam and connector controls, 16384 winding-sector identities")
