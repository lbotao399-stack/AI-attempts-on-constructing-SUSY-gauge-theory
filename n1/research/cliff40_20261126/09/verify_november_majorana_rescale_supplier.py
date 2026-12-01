"""Exact rational checks of retained/external coefficient transformations only."""
from fractions import Fraction as Q
from random import Random
r = Random(143268)
def mul(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j: continue
            inversions=sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
            out[i|j]=out.get(i|j,Q(0))+(-1)**inversions*x*y
    return {i:x for i,x in out.items() if x}
def res(a,w,n):
    return {i:x*w**(i&((1<<n)-1)).bit_count() for i,x in a.items()}
def ber(a,n):
    return {i>>n:x for i,x in a.items() if i&((1<<n)-1)==(1<<n)-1}
def smul(a,w): return {i:x*w for i,x in a.items() if x*w}
def norm(a,h,rho,n):
    return sum(abs(x)*h**(i&((1<<n)-1)).bit_count()*rho**(i>>n).bit_count() for i,x in a.items())
def poly(n):
    a={}
    for _ in range(12):
        a[r.randrange(1<<n)]=Q(r.randint(-4,4),r.randint(1,4))
    return {i:x for i,x in a.items() if x}
for _ in range(350):
    n=2*r.randint(1,3); w=Q(r.randint(1,8),r.randint(1,8))
    h=Q(r.randint(1,5),r.randint(1,5)); rho=Q(r.randint(1,5),r.randint(1,5))
    a,b=poly(n+2),poly(n+2)
    assert res(mul(a,b),w,n)==mul(res(a,w,n),res(b,w,n))
    assert res(res(a,w,n),1/w,n)==a
    assert ber(res(a,w,n),n)==smul(ber(a,n),w**n)
    assert ber(mul(b,res(a,w,n)),n)==smul(ber(mul(res(b,1/w,n),a),n),w**n)
    assert ber(mul(res(a,w,n),b),n)==smul(ber(mul(a,res(b,1/w,n)),n),w**n)
    assert norm(res(a,w,n),h,rho,n)==norm(a,w*h,rho,n)
    assert norm(res(a,w,n),h,rho,n)<=max(1,w)**n*norm(a,h,rho,n)
for B in range(1,5):
    d=12*(2*B+1)**4
    w=Q(11,10)
    assert w**d > (Q(11,10))**(12*B)
print("PASS 350 complete exterior/radius/left/right/top controls + 4 exact support saturation controls")
