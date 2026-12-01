from fractions import Fraction as F
from itertools import product

# Jets (value, bare mass derivative) on the original AP finite model.
def add(x,y): return x[0]+y[0], x[1]+y[1]
def mul(x,y): return x[0]*y[0], x[1]*y[0]+x[0]*y[1]
def sc(s,x): return s*x[0],s*x[1]
def div(x,y): return x[0]/y[0], (x[1]*y[0]-x[0]*y[1])/y[0]**2
def det(x,y): return add(mul(x[0],y[1]),sc(-1,mul(x[1],y[0])))

checks=0
for N,k0,k in product([36,42,60,72,96],[10,16,28],[1,2,4]):
    t=N//3
    q={j:F(N-j,N) for j in (1,2)}
    holes={sg:k0+sg*k for sg in (1,-1)}
    zp=[(q[j]**(N*n),N*(holes[sg]-n)*q[j]**(N*n))
         for j,sg,n in product((1,2),(1,-1),(0,1))]
    Z=(sum(x[0] for x in zp),sum(x[1] for x in zp))
    def cg(j,sg,u):
        ksg=holes[sg]
        x=q[j]**u
        y=q[j]**(N-u)
        return div((x+y,(N*ksg-u)*x+(N*ksg-(N-u))*y),Z)
    cvs=[add(cg(j,1,t),cg(j,-1,t)) for j in (1,2)]
    dg={(j,sg):sc(F(1,2),add(cg(j,sg,t+1),sc(-1,cg(j,sg,t-1))))
        for j,sg in product((1,2),(1,-1))}
    ds=[add(dg[j,1],dg[j,-1]) for j in (1,2)]
    W=det(cvs,ds)
    for sg in (1,-1):
        tau=[sc(2,dg[1,sg]),ds[1]]
        P=det(tau,ds)
        ratio=div(sc(2,P),W)
        assert W[0] < 0
        assert P[0] == 0
        assert ratio[1] == sg*2*N*k*ds[0][0]*ds[1][0]/W[0]
        assert sg*ratio[1] < 0
        checks+=4

# Modular domination in noncommuting real matrices: D^-1 G = C acts
# between exact balanced arc cut factors; any upper matrix norm works.
def trn(A): return list(map(list,zip(*A)))
def mm(A,B): return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)]
                       for row in A]
def d2(a,b): return [[F(a),F(0)],[F(0),F(b)]]
def sub(A,B): return [[x-y for x,y in zip(r,s)] for r,s in zip(A,B)]
def norm_f2(A): return sum(x*x for r in A for x in r)
for l1,l2,aa,bb in product((F(1,2),F(2,3),F(3,4)),(F(1,3),F(2,5)),(1,2,3),(1,2,3)):
    A=[[F(2),F(-1,2)],[F(3,5),F(1)]]
    n=2*aa+2*bb
    D=d2(l1**(n//2),l2**(n//2))
    G=mm(mm(d2(l1**aa,l2**aa),A),d2(l1**bb,l2**bb))
    C=mm(mm(d2(l1**(-bb),l2**(-bb)),A),d2(l1**bb,l2**bb))
    assert G == mm(D,C)
    slack=sub(d2(norm_f2(C)*l1**n,norm_f2(C)*l2**n),mm(G,trn(G)))
    assert slack[0][0]>=0 and slack[1][1]>=0
    assert slack[0][0]*slack[1][1]-slack[0][1]**2>=0
    checks+=3
print(f"{checks} exact AP two-arc signed slope and noncommuting modular domination checks")

# Weighted S4 bound for arbitrary (not rho-diagonal) F>=0 and C.
# Avoid fourth-root algebra by rational fourth powers for rho weights.
def trace(A): return sum(A[j][j] for j in range(len(A)))
def hs2(A): return trace(mm(A,trn(A)))
checks2=0
for r,s,x,y in product((F(1,2),F(2,3)),(F(1,3),F(3,5)), (F(-2,3),F(0),F(1,5)), (F(-1,7), F(2,5))):
    # Finite positive unnormalized rho fixture; inequalities are homogeneous.
    D=d2(r,s)
    D2=mm(D,D)
    D4=mm(D2,D2)
    C=[[1,x],[y,2]]
    T=[[1,x],[y,-1]]
    Fop=mm(T,trn(T))
    B=mm(mm(D,mm(C,trn(C))),D)
    A=mm(mm(D,Fop),D)
    lhs=trace(mm(A,B))
    assert lhs==trace(mm(mm(D2,Fop),mm(D2,mm(C,trn(C)))))
    assert hs2(A)<=trace(mm(D4,mm(Fop,Fop)))
    assert lhs*lhs<=trace(mm(D4,mm(Fop,Fop)))*hs2(B)
    checks2+=3
print(f"{checks2} exact noncommuting weighted Schatten-4 inequalities")
