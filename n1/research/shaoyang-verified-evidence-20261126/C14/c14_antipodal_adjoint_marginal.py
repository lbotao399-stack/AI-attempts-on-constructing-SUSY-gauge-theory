def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def from_chain(*xs):
    out=xs[0]
    for x in xs[1:]: out=mul(out,x)
    return out
def diag(a,b): return [[a,0],[0,b]]
def tr(a): return sum(a[i][i] for i in range(len(a)))
S=[[5,1],[1,3]]
E,F=diag(1,0),diag(0,1)
X,Y=diag(2,3),diag(6,5)
L=2
W=from_chain(S,S)
assert mul(S,E)!=mul(E,S)
r=tr(from_chain(E,W,F,W))
r1=tr(from_chain(mul(E,X),W,F,W))
r2=tr(from_chain(mul(E,X),W,mul(F,Y),W))
B=from_chain(E,W,F)
assert r==sum(x*x for row in B for x in row)
assert (r,r1,r2)==(64,128,640)
assert 0<=r1<=6*r and 0<=r2<=6**2*r
assert sum(tr(from_chain(H,W,G,W)) for H in (E,F) for G in (E,F))==tr(from_chain(W,W))
print("noncommuting disjoint endpoint bins; exact antipodal mass and two derivative marks",r,r1,r2)
