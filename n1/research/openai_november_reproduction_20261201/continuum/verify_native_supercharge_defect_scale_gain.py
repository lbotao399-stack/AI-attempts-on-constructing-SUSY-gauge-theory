"""Exact source derivative, all-leaf linear Bianchi and inverse-free EOM algebra."""
from fractions import Fraction as Q
from itertools import product, combinations
import sympy as S

# Mark padding + two-arc width telescope (normalization cancels by a shared factor).
count=0
for r,s in product([Q(1),Q(19,20),Q(3,7),Q(5,11)], repeat=2):
    z=r/s
    for h in range(1,7):
        W=sum(z**(h-1-2*j) for j in range(h))
        assert W*(z-z**-1)==z**h-z**(-h)
        assert W>0 and W==sum(z**(-h+1+2*j) for j in range(h))
        for m,A in product([-Q(1,2592),Q(0),Q(1,2592)],[-Q(2,7),Q(0),Q(7,5)]):
            chi,phi,gamma=Q(2,3),Q(1,7),-1
            Dchi=(z-z**-1)*chi/2
            Cchi=(z+z**-1)*chi/2
            DT=((1+m)*chi-Cchi+gamma*Dchi+phi)/2
            DQ=gamma*Dchi+(A-2)*DT
            assert W*DQ==W*((1-A/2)*(Cchi-chi-(m*chi+phi))+A*gamma*Dchi/2)
        count+=1
print(f'{count} exact two-arc width and mixed-charge cut algebra controls')

# Linearized four-leaf clover on a periodic cubic patch with actual oriented links.
n=6
sites=list(product(range(n),repeat=3))
def move(x,d):
    i=abs(d)-1
    return tuple((u+(1 if d>0 else -1))%n if k==i else u for k,u in enumerate(x))
for color in range(3):
    def link(x,d):
        i=abs(d)
        if d<0: return -link(move(x,d),i)
        return (9*(x[0]+2)**2+((x[1]+3)*(x[2]+5)+i+color)**3+i*x[0]*x[1]) % (31+2*color)
    def face(x,a,b):
        y=x; vals=0
        for d in [a,b,-a,-b]:
            vals+=link(y,d)
            y=move(y,d)
        assert y==x
        return vals
    def cl(x,i,j):
        return Q(sum(face(x,a,b) for a,b in [(i,j),(j,-i),(-i,-j),(-j,i)]),4)
    for x in sites:
        assert sum(cl(move(x,i),j,k)-cl(move(x,-i),j,k) for i,j,k in [(1,2,3),(2,3,1),(3,1,2)])==0
print(f'{3*len(sites)} exact all-leaf linear spatial Bianchi controls on periodic links')

# Direct monomial exterior EOM test, including vacuum-Pfaffian zeros.
n=6
def mult(x,y):
    if x & y:return (0,0)
    sg=sum((y & ((1<<i)-1)).bit_count() for i in range(n) if x>>i&1)
    return (x|y,(-1)**sg)
def poly_mul(a,b):
    ans={}
    for x,c in a.items():
        for y,d in b.items():
            p,k=mult(x,y)
            if k: ans[p]=ans.get(p,0)+c*d*k
    return ans
def exp2(A):
    a={(1<<i)|(1<<j):-A[i,j] for i,j in combinations(range(n),2)}
    r={0:1}; p={0:1}
    for k in range(1,1+n//2):
        p={u:c/k for u,c in poly_mul(p,a).items()}
        for u,c in p.items(): r[u]=r.get(u,0)+c
    return r
cz=0
for kind in [0,1,2]:
    A=S.zeros(n)
    for i,j in combinations(range(n),2):
        A[i,j]=Q(2+i+3*j,(i+1)*(j+2)) if kind==0 or (i<5 and j<5-kind) else Q(0)
        A[j,i]=-A[i,j]
    w=exp2(A)
    if kind: assert w.get((1<<n)-1,0)==0
    for i in range(n):
        R={1<<j:A[i,j] for j in range(n)}
        for v in range(1<<n):
            if v>>i&1:continue
            assert poly_mul(poly_mul(R,{v:1}),w).get((1<<n)-1,0)==0
            cz+=1
print(f'{cz} exact inverse-free Berezin EOM controls (with singular vacuum)')

# Positive width square from two single oriented derivative/charge correlations.
lam=[Q(1),Q(9,11),Q(19,20),Q(3,8)]
for h in range(1,5):
    for over in range(1,4):
        vals=[(r/t, Q(over+i**2,17)) for i,(r,t) in enumerate(product(lam,repeat=2))]
        d=lambda z:(z**h-z**(-h))/2
        J=lambda sh:sum(w*z**(-sh)*d(z) for z,w in vals)
        assert (J(-h)-J(h))/2==sum(w*d(z)**2 for z,w in vals)
print('12 exact single-insertion native width-square identities')
