from fractions import Fraction as F
from itertools import product
# Four physical signed slots; three external marks including one even.
phys=(1,-1,1,-1); ext=(1,-1,2); odd=(1,1,0)
def ch(m,charges): return sum(x for i,x in enumerate(charges) if m>>i&1)%4
def deg(m):return m.bit_count()
def plus(a,b):
    c=dict(a)
    for k,v in b.items():c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items() if v}
def wedge(a,b):
    c={}
    for (I,m),x in a.items():
        for (J,n),y in b.items():
            if I&J or m&n:continue
            # Literal external cross count: physical/marker crossing
            # plus sorting; swap count is 3 per pair of odd marks.
            oi=sum(odd[i] for i in range(3) if I>>i&1)
            oj=sum(odd[j] for j in range(3) if J>>j&1)
            inv=oi*oj+sum(odd[i]*odd[j] for i in range(3) for j in range(i) if I>>i&1 and J>>j&1)
            inv+=sum((n&((1<<i)-1)).bit_count() for i in range(4) if m>>i&1)
            c=plus(c,{(I|J,m|n):x*y*(-1)**inv})
    return c
def split(a,e):return {k:v for k,v in a.items() if (ch(k[1],phys)-ch(k[0],ext))%4==2*e}
def radius(a,I,h):return sum(abs(v)*h**deg(m) for (J,m),v in a.items() if I==J)
for seed in range(40):
    A={(I,m):F((seed+3*I+5*m)%9-4,7) for I,m in product(range(8),range(16)) if (ch(m,phys)-ch(I,ext))%2==0}
    B={(I,m):F((seed*2+I+7*m)%11-5,9) for I,m in product(range(8),range(16)) if (ch(m,phys)-ch(I,ext))%2==0}
    # Explicit unmarked heat pair of charge 2, plus scalar.
    H={(0,0):F(2,3),(0,5):F(7,11)}
    for X,Y in [(A,B),(A,H),(H,B)]:
        C=wedge(X,Y)
        for e in (0,1):
            assert split(C,e)==plus(wedge(split(X,0),split(Y,e)),wedge(split(X,1),split(Y,1-e)))
        for S in range(8):
            lhs=sum(radius(split(C,e),S,F(3,4)) for e in (0,1))
            rhs=sum(radius(X,I,F(1))*radius(Y,S^I,F(1)) for I in range(8) if I&S==I)
            assert lhs<=rhs
            if Y is H:assert rhs==radius(X,S,F(1))*radius(H,0,F(1))
print("PASS: 240 charge-defect identities, 960 true label-partition radius caps, 320 unmarked no-inflation identities")
