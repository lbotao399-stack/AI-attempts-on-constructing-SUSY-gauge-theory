from itertools import permutations,product
from fractions import Fraction
C=list(product(permutations(range(4)),product((False,True),repeat=4)))
assert len(C)==384 and sum(Fraction(1,384) for _ in C)==1
def signed(h,x,n):
    p,s=h;y=[0]*4
    for i in range(4):y[p[i]]=(x[i] if s[i] else -x[i])%n
    return tuple(y)
def invh(h):
    p,s=h;a=tuple(p.index(i) for i in range(4))
    return a,tuple(s[a[i]] for i in range(4))
def add(x,y,n):return tuple((a+b)%n for a,b in zip(x,y))
def sub(x,y,n):return tuple((a-b)%n for a,b in zip(x,y))
def shift(x,i,j,n):return tuple((a+j*(k==i))%n for k,a in enumerate(x))
def centered(h,c,x,n):return add(c,signed(h,sub(x,c,n),n),n)
def sto(h,c,e,n):
    x,i=e;p,s=h;y=centered(h,c,x,n)
    return (y if s[i] else shift(y,p[i],-1,n),p[i])
c=0
for n in (2,3,4):
    ctr=(n-1,0,1,n-1)
    for h in C:
       H=invh(h)
       assert invh(H)==h
       p,s=h
       for x in product(range(n),repeat=4):
           assert centered(H,ctr,centered(h,ctr,x,n),n)==x
           for i in range(4):
                e=(x,i)
                assert sto(H,ctr,sto(h,ctr,e,n),n)==e
                assert sto(h,ctr,sto(H,ctr,e,n),n)==e
                for step in (-1,1):
                    assert centered(h,ctr,shift(x,i,step,n),n)==shift(centered(h,ctr,x,n),p[i],step*(1 if s[i] else -1),n)
                c+=1
print(f'PASS {c} literal finite signed stored-link inverse and endpoint identities, weight sum exact')
