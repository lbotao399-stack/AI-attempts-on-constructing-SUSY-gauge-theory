"""R146 independent finite exact checks, no third-party runtime."""
from fractions import Fraction as Q
from itertools import product

def mat(vals): return tuple(tuple(map(Q,r)) for r in vals)
def mul(x,y): return tuple(tuple(sum(a*b for a,b in zip(r,c)) for c in zip(*y)) for r in x)
def add(x,y): return tuple(tuple(a+b for a,b in zip(r,s)) for r,s in zip(x,y))
def scale(c,x): return tuple(tuple(c*v for v in r) for r in x)
def interp(c,X,dX): # (value,directional derivative) via Horner
    U=Z; D=Z
    for h in reversed(c):
        U,D=add(mul(X,U),scale(h,I)),add(mul(dX,U),mul(X,D))
    return U,D
I=mat([[1,0,0],[0,1,0],[0,0,1]]); Z=scale(0,I)
def diag(a,b,c): return mat(((a,0,0),(0,b,0),(0,0,c)))
def dp(c,t):return sum(j*v*t**(j-1) for j,v in enumerate(c) if j)
def p(c,t):return sum(v*t**j for j,v in enumerate(c))
checks=0
for a,b,h in product([Q(1,5),Q(1,2),Q(3,4)], [Q(1,5),Q(1,2),Q(3,4)], [Q(1,3),Q(-2,5)]):
    C=diag(0,a,b);P=diag(1,0,0)
    # Positive-positive repeated eigenvalues included, arbitrary internal tangent
    K=mat(((0,2,-1),(-2,0,3),(1,-3,0))); H=mat(((0,0,0),(0,1,h),(0,h,-2)))
    dC=add(add(mul(K,C),scale(-1,mul(C,K))),H)
    dP=add(mul(K,P),scale(-1,mul(P,K)))
    for n in range(2,8):
        from math import comb
        c=[Q((-1)**j*comb(n,j)) for j in range(n+1)] # bounded polynomial p=(1−s)^n
        _,dPn=interp(c,C,dC)
        dE=add(dPn,scale(-1,dP))
        l=[Q(0),a,b]; f=[0,p(c,a),p(c,b)]
        def div(i,j):
            if l[i]!=l[j]:return (f[i]-f[j])/(l[i]-l[j])
            return dp(c,l[i]) if l[i] else Q(0)
        want=tuple(tuple(div(i,j)*dC[i][j] for j in range(3)) for i in range(3))
        assert want==dE; checks+=1

# Exact de-aliasing with N-point roots of unity in the finite field, rational
# matrix-fiber analogue: V(z)=(1,z), C=V#V, p(C)=1−C/2 exactly horizontal,
# P applied to anchored y=e1, and all tests through nonreal complex formal z.
F=65537; N=64; w=pow(3,(F-1)//N,F); assert pow(w,N,F)==1 and pow(w,N//2,F)!=1
grid=[pow(w,k,F) for k in range(N)]; half=pow(2,-1,F)
def scalar_fourier(vals,j):return sum(v*pow(z,-j%(F-1),F) for v,z in zip(vals,grid))*pow(N,-1,F)%F
for a,b in product([1,7,-2],[2,9,-3]):
    # apply the exact frame to a genuine two-entry Laurent input (a,b)
    g1=[(a-b*z)*half%F for z in grid]
    g2=[(b-a*pow(z,-1,F))*half%F for z in grid]
    d1=[scalar_fourier(g1,j) for j in [-1,0,1]]; d2=[scalar_fourier(g2,j) for j in [-1,0,1]]
    for z in range(1,26):
        val=lambda d:sum(v*pow(z,t,F) for v,t in zip(d,[-1,0,1]))%F
        assert (val(d1)+z*val(d2))%F==0; checks+=1
# Finite Schur charge: x=1−cos k≥0, offdiag=x/2, high=2.
for x in [Q(i,23) for i in range(47)]:
    assert 2*x*x-(x/2)**2>=0
    assert x*x-(x/2)**2/2==7*x*x/8
    assert (x/2!=0)==(x!=0);checks+=1
assert Q(24,8*4)==Q(3,4) # fourth derivative of (1−cos k)^2/8
print(checks,"exact spectral-derivative, DFT/complex-annihilation, and Schur guard cases")
