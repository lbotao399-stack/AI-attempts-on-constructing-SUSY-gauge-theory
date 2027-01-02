"""Exact centered AP seam pullback for all proper signed axis permutations."""
from itertools import permutations,product
import sympy as S
exec(open('verify_flat_constant_fierz.py').read().split('checks=0')[0])
checks=0
G=S.diag(1,1,-1,-1); J=C*G
from itertools import combinations
for i,j in combinations(range(4),2):
    U=S.eye(4)+g[i]*g[j]
    assert (U.T*C*U-2*C).applyfunc(S.simplify)==S.zeros(4)
    assert (U*J*U.T-2*J).applyfunc(S.simplify)==S.zeros(4)
    assert U*G==G*U
    for k in range(4):
        # U gamma_i U^-1 = -gamma_j; U gamma_j U^-1=gamma_i.
        expect=-g[j] if k==i else (g[i] if k==j else g[k])
        assert (U*g[k]*U.conjugate().T-2*expect).applyfunc(S.simplify)==S.zeros(4)
        checks+=1
    assert S.simplify(U.det())==4
    checks+=4
def lift(x,N):return tuple(a-N if a>N//2 else a for a in x)
def rot(x,pi,s):
    y=[0]*4
    for i in range(4):y[pi[i]]=s[i]*x[i]
    return tuple(y)
def wrap(x,N):return tuple(a%N for a in x)
def move(x,i,d,N):return tuple((a+d)%N if j==i else a for j,a in enumerate(x))
def eps(x,i,N):return -1 if x[i]==N//2 else 1
def phase(x,pi,s,N):
    a=rot(lift(x,N),pi,s);b=lift(wrap(a,N),N)
    return (-1)**sum((u-v)//N for u,v in zip(a,b))
for N in (2,4):
    for pi in permutations(range(4)):
        det=(-1)**sum(pi[i]>pi[j] for i in range(4) for j in range(i+1,4))
        for s in product([-1,1],repeat=4):
            if det*s[0]*s[1]*s[2]*s[3]!=1:continue
            for x in product(range(N),repeat=4):
                y=wrap(rot(x,pi,s),N);px=phase(x,pi,s,N)
                for i in range(4):
                    xx=move(x,i,1,N);yy=move(y,pi[i],s[i],N)
                    assert wrap(rot(xx,pi,s),N)==yy
                    ey=eps(y if s[i]==1 else yy,pi[i],N)
                    assert eps(x,i,N)*px*phase(xx,pi,s,N)==ey
                    checks+=2
print('PASS',checks,'exact gamma/C/J spin and AP seam permutation identities.')
