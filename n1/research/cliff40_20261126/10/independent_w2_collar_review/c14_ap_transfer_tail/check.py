from fractions import Fraction as F
# S normalized: two-dimensional top and three nontrivial excited eigenvalues.
s=list(map(F,('1','1','.4','.3','.1')))
Y=[[0,1,0,0,1],[2,0,2,0,0],[0,1,1,2,0],[1,0,1,0,0],[0,1,0,1,3]]
B=[[0,1,0,1,0],[1,0,1,0,1],[1,2,0,1,0],[0,0,1,1,1],[2,0,1,0,2]]
def cap(X):
    return max(sum(map(abs,row)) for row in X)*max(sum(map(abs,row)) for row in zip(*X))
# Rational upper bound via ||X||_2 <= sqrt(||X||_1 ||X||_infty).
def intcap(X):
    k=cap(X)
    return next(i for i in range(k+1) if i*i>=k)
def block(I,J,t,u):
    return sum(Y[i][j]*B[j][i]*s[j]**t*s[i]**u for i in I for j in J)
P,Q=range(2),range(2,5)
r=s[2]; d=len(P); H1=sum(s)
h=lambda k:sum(x**k for x in s[2:])
g=lambda k:r**(k-1)*(H1-d)
for t,u in ((1,1),(1,4),(3,4),(4,3),(8,8)):
    PP,PQ,QP,QQ=(block(i,j,t,u) for i,j in ((P,P),(P,Q),(Q,P),(Q,Q)))
    assert all(v!=0 for v in (PP,PQ,QP,QQ))
    n=t+u+2
    gap=abs((PP+PQ+QP+QQ)/(d+h(n))-F(PP,d))
    C=intcap(Y)*intcap(B)
    exact=C*(d*(r**t+r**u)+h(n-2)+h(n))/(d+h(n))
    coarse=C*(r**t+r**u+(g(n-2)+g(n))/d)
    assert h(n-2)<=g(n-2) and h(n)<=g(n)
    assert 0<gap<=exact<=coarse
    print(t,u,'gap=',gap,'bound=',coarse)
print('PASS five exact AP arc pairs; all four blocks nonzero, r=2/5')
