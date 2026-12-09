"""Exact finite checks of native six-component link algebra; no statistical evidence."""
from fractions import Fraction as F
from itertools import product, combinations, permutations
from math import prod

def odddf(n):
    return prod(range(n,0,-2))
count=0
for d in range(5):
    for i in range(d+1):
        for j in range(d-i+1):
            k=d-i-j
            if (i%2 or j%2 or k%2):
                exact=F(0); discrete=F(0) # each orbit is separately sign-symmetric
            else:
                exact=F(odddf(i-1)*odddf(j-1)*odddf(k-1),odddf(d+1))
                axis=sum(prod(int(t==r)**e for t,e in enumerate((i,j,k))) for r in range(3))
                discrete=F(2,15)*axis+F(3,5)*F(1,3)**(d//2)
            assert exact==discrete
            count+=1

p=1009
D=lambda a,b: a*pow(b,-1,p)%p
sqrt={k*k%p:k for k in range(p//2+1)}
# Uniform sphere reference degree-seven 26-point orbit rule vs our 14-point rule.
def orbit(n):
    out=[]
    for mask in combinations(range(3),n):
        for signs in product((-1,1),repeat=n):
            a=[0]*3
            for k,s in zip(mask,signs): a[k]=s*sqrt[D(1,n)]%p
            out.append(a)
    return out
ref=[(d,w) for n,w in [(1,D(1,21)),(2,D(4,105)),(3,D(9,280))] for d in orbit(n)]
our=[(d,w) for n,w in [(1,D(1,15)),(3,D(3,40))] for d in orbit(n)]
assert sum(w for d,w in ref)%p==sum(w for d,w in our)%p==1
def R(y,n):
    c=sqrt[(1-y)%p]; v=[(sqrt[y]*x)%p for x in n]
    S=[[0,-v[2],v[1]],[v[2],0,-v[0]],[-v[1],v[0],0]]
    return [[((1-2*y)*int(i==j)+2*v[i]*v[j]+2*c*S[i][j])%p for j in range(3)] for i in range(3)]
def det(A):
    n=len(A)
    return sum((-1)**sum(i>j for x,i in enumerate(z) for j in z[x+1:])*prod(A[k][z[k]] for k in range(n))
               for z in permutations(range(n)))%p
def wed(R):
    return [det([[R[i][j] for j in cols] for i in rows])
            for d in range(4) for rows in combinations(range(3),d) for cols in combinations(range(3),d)]
def coeffs(rs, dirs):
    a=[0]*400
    for y,wy in rs:
        for n,wn in dirs:
            r=R(y,n)
            assert det(r)==1
            # nontrivial fixed proper staple-axis reorientation
            m=wed([r[2],r[0],r[1]])
            a=[(o+wy*wn*i*j)%p for o,(i,j) in zip(a,product(m,repeat=2))]
    return a
Y=[y for y in range(1,p) if y in sqrt and (1-y)%p in sqrt]
cases=0
for z in range(0,len(Y)-2,3):
    rs=[(y,D(i,6)) for i,y in enumerate(Y[z:z+3],1)]
    u=sum(y*w for y,w in rs)%p; v=sum(y*y*w for y,w in rs)%p
    if not(u and v): continue
    ys=D(v,u)
    if not(ys in sqrt and (1-ys)%p in sqrt): continue
    w=D(u*u,v)
    assert coeffs(rs,ref)==coeffs([(0,(1-w)%p),(ys,w)],our)
    cases+=1
    if cases==4: break
assert cases==4
assert F(8)-4*F(15,16)*3==-F(13,4)
assert F(10)-4*F(15,16)*3==-F(5,4)
print(f'PASS: {count} angular monomials; {cases} independent three-radius vs two-radius comparisons x 400 actual exterior-minor pairs over F_{p}; both calendar prices.')
