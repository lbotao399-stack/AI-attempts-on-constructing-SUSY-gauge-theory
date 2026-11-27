from fractions import Fraction as F
N=6
def ap(i,n=N):q,j=divmod(i,n);return j,(-1)**(q%2)
def mv(K,a):
    return [[ap(i+a)[1]*ap(j+a)[1]*K[ap(i+a)[0]][ap(j+a)[0]] for j in range(N)] for i in range(N)]
def twirl(K):
    X=[mv(K,a) for a in range(N)]
    return [[sum(A[i][j] for A in X)/N for j in range(N)] for i in range(N)]
def norm(A):return sum(v*v for row in A for v in row)
sub=lambda A,B:[[x-y for x,y in zip(u,v)] for u,v in zip(A,B)]
def get(A,i,j):
    (x,s),(y,t)=ap(i),ap(j)
    return s*t*A[x][y]
def diff(K):return [[(get(K,i+1,j)-get(K,i-1,j))/2 for j in range(N)] for i in range(N)]
K=[[F((i+3)*(j+5)*((3*i+j)%4-1),7) for j in range(N)] for i in range(N)]
P=twirl(K)
assert twirl(P)==P and mv(P,1)==P
assert norm(K)==norm(P)+norm(sub(K,P))
assert diff(P)==twirl(diff(K))
for A in (K,diff(K)):
    E=sub(A,twirl(A))
    for d in (0,2,3,5):
        r=[get(E,a+d,a) for a in range(N)]
        assert sum(r)==0 and sum(v*v for v in r)<=norm(sub(K,P))
N=36; d=12
assert all(x%N!=0 for x in (2,2*d,2*d+2,2*d-2))
assert F(N,8)==F(9,2)
print("PASS inverse-free AP twirl (including wraps), derivative and exact Frobenius imbalance identities")
