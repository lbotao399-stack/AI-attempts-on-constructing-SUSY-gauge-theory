import sympy as S
from itertools import product
I=S.I
t=S.symbols('t', real=True)
pa=[S.Matrix([[0,1],[1,0]]), S.Matrix([[0,-I],[I,0]]), S.diag(1,-1)]
id2=S.eye(2); Id=S.eye(4)
gam=[S.kronecker_product(pa[0],x) for x in pa]+[S.kronecker_product(pa[1],id2)]
zero=S.zeros(4)
def mul(a,b):
    return [sum((a[j]*b[n-j] for j in range(n+1)),zero) for n in range(4)]
def ws(q,L):
    return [zero, I*sum((g*x/L for g,x in zip(gam,q)),zero),
            Id*sum(x*x for x in q)/(2*L**2),
            (-I)*sum((g*x**3/(6*L**3) for g,x in zip(gam,q)),zero)]
n=0
for L,q in product(map(S.Integer,(1,3,9,27,3**11)),[(1,0,0,0),(1,2,0,0),(1,-2,3,1),(0,0,0,1)]):
    c=(1-1/L)/2
    X=[L*u for u in ws(q,L)]
    den=[Id,c*X[1],c*X[2]-(1-L**(-2))*sum(x*x for x in q)*Id/12,c*X[3]]
    ep=[]
    for j in range(4):
        ep.append(X[j]-sum((den[k]*ep[j-k] for k in range(1,j+1)),zero))
    coarse=ws(q,S.Integer(1))
    target=(-I)*(1-L**(-2))*sum((g*x*(sum(y*y for y in q)-x*x) for g,x in zip(gam,q)),zero)/6
    assert all(S.simplify(a-b)==zero for a,b in zip(ep[:3],coarse[:3]))
    assert S.simplify(ep[3]-coarse[3]-target)==zero
    assert all(S.simplify(a-b)==zero for a,b in zip(mul(den,ep),X))
    n+=1
print(n,'exact formal Clifford convolutions')
