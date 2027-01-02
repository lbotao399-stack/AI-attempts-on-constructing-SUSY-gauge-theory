"""Exact left inverse on all 16 torus types, with an SU(3) projected forward plaquette."""
from itertools import combinations, combinations_with_replacement,product
import sympy as s
axes=range(4)
planes=list(combinations(axes,2))
columns=list(combinations_with_replacement(range(6),2))
def row(n,k,d):
    p={}
    def add(x,plane,r):
        p.setdefault(x,[0]*6)[plane]+=r
    for (x,mu),v in k.items():
        for idx,(a,b) in enumerate(planes):
            if mu not in (a,b): continue
            c,sign=(b,1) if mu==a else (a,-1)
            y=x[:c]+((x[c]-1)%n[c],)+x[c+1:]
            add(x,idx,sign*v)
            add(y,idx,-sign*v)
    return [sum(f[i]*f[j]*(1 if d==2 else f[i]**2+f[j]**2)
            for f in p.values()) for i,j in columns]
def pattern(i):
    z=123+i
    k={}
    for x,mu in product(product(range(2),repeat=4),axes):
        z=(1664525*z+1013904223)%2**32
        k[x,mu]=z//(2**30)-2
    return k
for n in product([2,4],repeat=4):
    m=s.Matrix([row(n,pattern(i),2) for i in range(20)]+[row(n,pattern(20),4)])
    a,b=m.to_DM().inv_den()
    inv=a.to_Matrix()
    assert m*inv==inv*m==b*s.eye(21) and b
    assert 2*sum(abs(v) for v in inv[:,:20])<313*abs(b)
    assert 48*sum(abs(v) for v in inv[:,20])<21*abs(b)
print('OK | 16 torus types, 21x21 exact two-sided inverses with sums below 313, 21')

pauli = [s.Matrix([[0,1],[1,0]]), s.Matrix([[0,-s.I],[s.I,0]]), s.diag(1,-1)]
gamma = [s.kronecker_product(pauli[1],v) for v in pauli]+[s.kronecker_product(pauli[0],s.eye(2))]
C=-s.kronecker_product(s.eye(2),s.I*pauli[1])*s.prod(gamma)
blades = []
for k in range(5):
    for labels in combinations(axes,k):
        b=s.prod((gamma[i] for i in labels), start=s.eye(4))
        assert (C*b).T == (-1 if k in (0,3,4) else 1)*C*b
        blades.append(b)
assert s.Matrix(16,16,lambda i,j:8*s.trace(blades[i].H*blades[j]))==32*s.eye(16)
for extent in (2,4,6):
    t=s.zeros(extent)
    for i in range(extent):
        t[i,(i+1)%extent]=-1 if i+1==extent else 1
    derivative=(t-t.T)/2
    for x in range(extent):
        moment=0
        for y in range(extent):
            lifts=[y-x+n*extent for n in (-1,0,1)]
            small=[r for r in lifts if abs(r)==min(map(abs,lifts))]
            moment+=sum(r*(-1 if (x+r-y)//extent%2 else 1) for r in small)*derivative[x,y]/len(small)
        assert moment==1
print('OK | 16 Clifford blades x 8 colours and AP derivatives across short and long seams')
