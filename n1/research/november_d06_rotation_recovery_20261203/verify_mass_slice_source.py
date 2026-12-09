"""R90 finite exact examples (not estimates for rough fields or continuum limits)."""
from collections import Counter
from itertools import product, combinations, permutations
import sympy as s

Q, M = s.Rational, s.Matrix
hits=Counter()
def check(group, condition):
    if not condition: raise AssertionError(group)
    hits[group]+=1

def exterior(A, sets, dA=None):
    m=len(sets)
    def f(a,b):
        i,j=sets[a],sets[b]
        if len(i)!=len(j): return 0
        if not i: return int(dA is None)
        h=A.extract(i,j)
        if dA is None: return h.det()
        dh=dA.extract(i,j)
        return sum(h[:, :k].row_join(dh[:, k]).row_join(h[:, k+1:]).det() for k in range(len(i)))
    return M(m,m,f)

for n in (2,3,4):
    sets=[z for k in range(n+1) for z in combinations(range(n),k)]
    holes=[tuple(j for j in range(n) if j not in z) for z in sets]
    signs=s.diag(*[(-1)**sum(i-j for j,i in enumerate(z)) for z in sets])
    C2=s.zeros(2**n)
    for k,z in enumerate(sets):
        if not {0,1}.intersection(z):
            C2[sets.index((0,1)+z),k]=1
    for b in (1,2):
        L=s.eye(n)+M(n,n,lambda i,j: Q((i+j+b)%3+1,4) if i>j else 0)
        B=L*L.T+s.eye(n); F=M(n,n,lambda i,j: (i+j+1)*(-1)**(i+j)) if b==2 else s.diag(*range(1,n+1))
        A=B.inv(); dA=-A*F*A
        G=B.det()*exterior(A,sets)
        dG=B.det()*((A*F).trace()*exterior(A,sets)+exterior(A,sets,dA))
        check("Fock/Jacobi", G==signs*exterior(B.T,holes)*signs)
        check("Fock/Jacobi", dG==signs*exterior(B.T,holes,F.T)*signs)
        check("Fock/det",G.det()==B.det()**(2**(n-1)))
        U=s.eye(2**n)+Q(2,5)*C2
        check("Fock/shear",U*G!=G*U)
        C=U*G*U.T
        # Even a moving determinant-one pairing shear contributes zero to log trace.
        for dU in (s.zeros(2**n),Q(3,7)*C2):
            dC=dU*G*U.T+U*dG*U.T+U*G*dU.T
            check("Fock/log-trace",(C.inv()*dC).trace()/2**n==(A*F).trace()/2)
        D=C2-C2.T
        check("Fock/commutator",(C.inv()*(C*D-D*C)).trace()==0)

def mul(P,T):
    a,b,c,d=P; w,x,y,z=T
    return (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)
def inv(P): return (P[0],-P[1],-P[2],-P[3])
I=(1,0,0,0)
def run(steps,links):
    acc=I
    for i in steps: acc=mul(acc,links[abs(i)-1] if i>0 else inv(links[abs(i)-1]))
    return acc
for t in (Q(1,9),Q(1,3),Q(1,2),Q(1)):
    c=(1-t*t)/(1+t*t);v=2*t/(1+t*t)
    links=[I,(c,v,0,0),(c,0,0,v)]
    scalar=run((2,3,-2,-3),links)[0]
    check("SU2/commutator",scalar==1-2*v**4)
    target=16*v**4*(1-v**4)
    check("SU2/adjoint",3-(4*scalar**2-1)==target)
    words=[w for w in product((-3,-2,-1,1,2,3),repeat=4) if all(w.count(k)==w.count(-k) for k in (1,2,3))]
    def deficit(w): return 4*(1-run(w,links)[0]**2)
    check("walk/multiplicity", len(words)==90)
    for w in words: check("walk/positivity",deficit(w)>=0)
    for z in (Q(7,2),Q(4)):
        check("walk/fourth-term", sum(deficit(w)/(16*z**5) for w in words)==8*target/(16*z**5))

# Two-site oriented link cut of a Wilson--Dirac hopping term, using a basis
# diagonalizing gamma_mu and an exact adjoint rotation. A true edge deletion
# can have rank 12, not necessarily the smaller rotation-difference rank.
for a,b in ((Q(3,5),Q(4,5)),(Q(5,13),Q(12,13))):
    R=M([[1,0,0],[0,a,-b],[0,b,a]]); P=s.diag(1,1,0,0)
    F=s.kronecker_product(P,R); B=s.kronecker_product(s.eye(4)-P,R.T)
    A=4*s.eye(24); E=s.zeros(24); E[:12,12:]=F; E[12:,:12]=B
    DC=A-E; diff=DC.T*DC-A.T*A
    check("link-cut/rank",E.rank()==12)
    check("link-cut/rank",diff.rank()<=2*E.rank())

axes=range(4); planes=list(combinations(axes,2))
def d(a,b):return int(a==b)
def alt(i,j,a,b):return d(i,a)*d(j,b)-d(i,b)*d(j,a)
for mu,nu,i,j in product(axes,repeat=4):
    check("wedge/projector",sum(alt(k,l,i,mu)*alt(k,l,j,nu) for k,l in planes)==d(i,j)*d(mu,nu)-d(i,nu)*d(j,mu))
for P,T in product(planes,repeat=2):
    if P!=T:
        check("wedge/sign-flip",any((-1)**sum(a==i for i in P+T)==-1 for a in axes))
check("wedge/permutation", {tuple(sorted(perm[i] for i in (0,1))) for perm in permutations(axes)}==set(planes))
# Clover leading *linearized/Abelian* flux for polynomial continuum field.
# Four adjacent unit plaquette integrals exactly cancel linear spatial jets.
x,y,h=s.symbols('x y h')
polys=[1,x,y,x*x,x*y,y*y]
for f,mean in zip(polys,[1,0,0,h*h/3,0,h*h/3]):
    avg=sum(s.integrate(f,(x,-h if i<0 else 0,0 if i<0 else h),(y,-h if j<0 else 0,0 if j<0 else h)) for i,j in product((-1,1),repeat=2))/(4*h*h)
    check("clover/flux",s.simplify(avg-mean)==0)

def moments(rows):
    mom=lambda k:sum(w*x**k for w,x in rows)
    assert mom(0)==1
    return mom(1),mom(2)-mom(1)**2
for n in (2,3,4):
    # Conditionally independent source insertions on a toy separated pivot set.
    for ext in (0,1):
        probs=[Q(i+1+ext,2*n+3) for i in range(n)]
        gaps=[Q((-1)**i*(i+2),3*n) for i in range(n)]
        rows=[(s.prod(probs[i] if v else 1-probs[i] for i,v in enumerate(u)),sum(gaps[i]*v for i,v in enumerate(u))) for u in product((0,1), repeat=n)]
        _,var=moments(rows)
        check("sparse/variance",var==sum(p*(1-p)*g*g for p,g in zip(probs,gaps)))
        check("sparse/normalization",n*(Q(1,n)*sum(g*g for g in gaps))==sum(g*g for g in gaps))
        e=Q(1,100); changed=[((1-e)*w,v) for w,v in rows]+[(e,0)]
        _,v2=moments(changed)
        check("rare/mixture",v2>=(1-e)*var)
for key,value in sorted(hits.items()):print(key,value)
print("TOTAL",sum(hits.values()))
