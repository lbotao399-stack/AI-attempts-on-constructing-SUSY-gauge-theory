from fractions import Fraction as F
from itertools import product
def rails(x,y):
    return (y**11*x**21,y**9*x**23)
def Wq(x,y):
    w1,w0=rails(x,y)
    return w1+w0,F(y*y-x*x,y*y+x*x)
def run(lam,a,b,Z=None,bnear=2):
    z=sum(x**36 for x in lam) if Z is None else Z
    n=len(lam); total=F(0); stats=[[F(0) for _ in range(3)] for _ in range(2)]
    for r,s in product(range(n),repeat=2):
        w,q=Wq(lam[r],lam[s]); W=w/(2*z)
        k=a[r][s]*b[s][r]
        j=int(max(lam[r],lam[s])>bnear*min(lam[r],lam[s]))
        stats[j][0]+=W*q*k
        stats[j][1]+=W*a[r][s]**2
        stats[j][2]+=W*b[s][r]**2
        total+=W*q*k
        x,y=rails(lam[r],lam[s])
        assert W*q==F(x-y,2*z)
    assert total==sum(v[0] for v in stats)
    for (n0,aa,bb),factor in zip(stats,[F(bnear*bnear-1,bnear*bnear+1),F(1)]):
        assert n0*n0<=factor*factor*aa*bb
    return total
p=(F(3),F(2),F(1))
a=tuple(map(tuple,[(0,2,0),(-1,0,3),(0,-4,0)]))
b=tuple(map(tuple,[(0,5,0),(7,0,-3),(0,11,0)]))
j=(1,2,0)
mat=lambda x:tuple(tuple(x[r][s] for s in j) for r in j)
baseline=run(p,a,b)
assert baseline==run(tuple(p[r] for r in j),mat(a),mat(b))
complete_z=sum(x**36 for x in p)+F(3,2)**36
assert abs(run(p,a,b,complete_z))<abs(baseline)
assert run(p,tuple(zip(*a)),tuple(zip(*b)))!=baseline
c=F(2)
res=lambda src:tuple(tuple(c*c*v for v in row) for row in src)
assert run(tuple(c*x for x in p),res(a),res(b))==baseline
# Row matrix identities for original gamma0 spin projection on unrotated chiB.
u1,u2=F(2,3),F(-3,7); g=(1,1,-1,-1); aa=(7,2,4,-3); bb=(2,-5,6,1)
# One exact skew C gauge, pairs the two γ0 eigenspaces, Cγ0 symmetric.
def C(x): return (x[2],x[3],-x[0],-x[1])
ell=lambda x:sum(y*z for y,z in zip(bb,C(x)))
gamma=lambda x:tuple(k*y for k,y in zip(g,x))
assert ell(tuple(u1*x-u2*y for x,y in zip(aa,gamma(aa))))==u1*ell(aa)-u2*ell(gamma(aa))
print("PASS oriented exact arc, overlap Cauchy, spin projection, reversal and true-denominator controls")
from ports import mark_row
Cmat=((0,0,1,0),(0,0,0,1),(-1,0,0,0),(0,-1,0,0))
Gmat=tuple(tuple(g[i] if i==j else 0 for j in range(4)) for i in range(4))
zero=(0,0,0,0); ex=(1j,2,0,0)
X=mark_row(F(3),F(2),aa,bb,ex,Cmat,Gmat,u1,u2,F(21))
Y=mark_row(F(3),F(2),aa,bb,zero,Cmat,Gmat,u1,u2,F(21))
B=mark_row(F(3),F(2),aa,zero,ex,Cmat,Gmat,u1,u2,F(21))
assert abs(X["signed"]-Y["signed"]-B["signed"]) < 1e-12*abs(X["signed"]) and B["signed"].imag!=0
assert abs(X['signed'])**2<=X['A']*X['B']
