from itertools import permutations, product
from fractions import Fraction

def add(x,y,n): return tuple((a+b)%n for a,b in zip(x,y))
def unit(i): return tuple(int(j==i) for j in range(4))
def signed(x,c,p,s,n):
    a=list(c)
    for i in range(4): a[p[i]]=(c[p[i]]+s[i]*(x[i]-c[i]))%n
    return tuple(a)
def odd(x):return tuple(2*a+1 for a in x)
def hard(x,n):return tuple(((a+2*n-1)//2)%n for a in x)
def soft(x,c,n,L):return tuple(((a-b)%n+(L-1)//2)//L%(n//L) for a,b in zip(x,c))
def par(x,c,n,L):return soft(hard(x,n),c,n,L)
channels=list(product(permutations(range(4)),product((-1,1),repeat=4)))
assert sum([Fraction(1,384) for _ in channels])==1
total=odd_count=oriented=bad_parent=0
for n,L,c in [(3,3,(2,0,1,2)),(6,3,(1,5,2,0)),(9,3,(8,1,0,3))]:
    for p,s in channels:
        for x in [(0,0,0,0),(n-1,n-1,n-1,n-1), c, (1,2,0,2)]:
            raw=odd(x)
            S=lambda r:signed(r,odd(c),p,s,2*n)
            assert hard(S(raw),n)==signed(x,c,p,s,n)
            assert par(S(raw),c,n,L)==soft(signed(x,c,p,s,n),c,n,L)
            odd_count+=1
            # Arbitrary fine sites do not commute with signed MID parent.
            for off in [(1,0,0,0),(0,1,1,0)]:
                v=add(raw,off,2*n)
                if hard(S(v),n)!=signed(hard(v,n),c,p,s,n):bad_parent+=1
            for i,j in [(i,j) for i in range(4) for j in range(i+1,4)]:
                # Initial mapped vertex belongs to the transformed face,
                # but need not equal its lower positive storage vertex.
                initial=S(raw)
                lower=initial
                for k in (i,j):
                    if s[k]<0: lower=add(lower,tuple(-a for a in unit(p[k])),2*n)
                verts={lower,add(lower,unit(p[i]),2*n),add(lower,unit(p[j]),2*n),
                       add(add(lower,unit(p[i]),2*n),unit(p[j]),2*n)}
                assert initial in verts
                assert verts=={S(raw),S(add(raw,unit(i),2*n)),S(add(raw,unit(j),2*n)),S(add(add(raw,unit(i),2*n),unit(j),2*n))}
                oriented += initial!=lower
                total+=1
assert bad_parent>0 and oriented>0
print(f'PASS: {odd_count} odd-root signed maps; {total} face incidence checks; {oriented} nonlower oriented anchors; {bad_parent} counterexamples to unrestricted hard parent equivariance; weights sum exactly 1')
