"""R91 finite exact algebra. Python stdlib only. No continuum convergence claim.

Clifford products use the 16 real blades of Cl(4,0) with trace 4 on identity
and zero elsewhere (complex phases in the two-vertex trace are explicit).
All integrations below are exact integrations of rational polynomial moments,
not numerical quadratures or tests of interacting ensembles.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import comb, factorial

counts = Counter()
def test(tag, lhs, rhs):
    if lhs != rhs:
        raise AssertionError((tag,lhs,rhs))
    counts[tag] += 1

def mul(a,b):
    c=Counter()
    for i,v in a.items():
        for j,w in b.items():
            swaps=sum((j & ((1<<k)-1)).bit_count() for k in range(4) if (i>>k)&1)
            c[i^j] += (-1)**swaps*v*w
    return c

def smul(a,q):
    return {i:q*v for i,v in a.items()}

def add(a,b):
    c=Counter(a); c.update(b); return c

def trace(*args):
    c={0:1}
    for a in args:
        c=mul(c,a)
    return 4*c.get(0,0)

def slash(x):
    return {1<<i:v for i,v in enumerate(x)}
g=[{1<<i:1} for i in range(4)]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
for i,j,k,l in product(range(4),repeat=4):
    delta=lambda i,j:int(i==j)
    test("gamma4",trace(g[i],g[j],g[k],g[l]),
         4*(delta(i,j)*delta(k,l)-delta(i,k)*delta(j,l)+delta(i,l)*delta(j,k)))
for k in [(1,-2,3,1),(0,0,0,0),(3,1,0,-1)]:
    for p in [(0,2,-1,3),(-1,2,1,0),(1,1,1,1)]:
        for m in (F(-1,5),F(2,7)):
            pk=tuple(a+b for a,b in zip(k,p))
            D=dot(p,p)+m*m
            for i,j in product(range(4),repeat=2):
                T=trace(slash(pk),g[i],slash(p),g[j])-m*m*trace(g[i],g[j])
                test("two_vertex_trace",T,4*(pk[i]*p[j]+pk[j]*p[i]
                                            -(i==j)*(dot(pk,p)+m*m)))
            # (d1 G)*i gamma2 numerator; real and imaginary Clifford blades.
            R=add(smul(mul(g[0],g[1]),D), smul(mul(slash(p),g[1]),-2*p[0]))
            I=smul(g[1],-2*m*p[0])
            test("dG_trace",trace(R,R)-trace(I,I),-4*D**2+32*p[0]**2*p[1]**2)
            test("dG_imag",trace(R,I)+trace(I,R),0)

# Uniform angular moments on S^3 from pair contractions E[n_i^2]=1/4,
# E[n_i^2*n_j^2]=(1+2 delta_ij)/(4*6).
for r in (F(0),F(2,3),F(3)):
    test("sphere",sum([r*r/4]*4),r*r)
    test("sphere",sum((1+2*(i==j))*r**4/24 for i,j in product(range(4),repeat=2)),r**4)
    for m in (F(-1,5),F(2,7)):
        D=m*m+r*r
        avg=-4*D**2+32*r**4/24
        test("sphere",avg,-F(4,3)*(3*m**4+6*m*m*r*r+2*r**4))
        d_avg=-16*m*D
        test("sphere",(d_avg*D-8*m*avg)/D**5,
             F(16,3)*m*(3*m**4+6*m*m*r*r+r**4)/D**5)

# All beta integrals by binomial expansion on [0,1].
def beta(a,b):
    return sum(F((-1)**t*comb(b-1,t),a+t) for t in range(b))
for a,b in product(range(1,13),repeat=2):
    test("beta",beta(a,b),F(factorial(a-1)*factorial(b-1),factorial(a+b-1)))
# Continuum dA^2 radial threshold, independent of bubble Feynman manipulation:
# r^3 dr, u=r²/m², then x=u/(1+u); normalized measure S³/(2pi)^4=1/(8pi²).
radial=3*beta(2,3)+6*beta(3,2)+beta(4,1)
test("radial",radial,1)
charges=(-1,0,1); TR=sum(e*e for e in charges)
test("charge",TR,2)
for m in (F(-1,7),F(1,4)):
    test("threshold",F(TR,4)*F(1,8)*F(8,3)/m*radial,F(TR,12)/m)
    test("threshold",F(TR,2)*m*beta(2,2)/(m*m),F(TR,12)/m)

# Exact Feynman shift and cancellation of the angular delta-contact derivative.
for m in (F(1,4),F(-3,8)):
    for x in (F(0),F(2,7),F(1,2),F(1)):
        z=x*(1-x)
        for p,k in ((F(-2,3),F(5,7)),(2,-3)):
            t=m*m+z*k*k; S=(p+x*k)**2
            test("shift",x*(m*m+(p+k)**2)+(1-x)*(m*m+p*p),t+S)
            test("contact",(-2*m)*(S+t)-4*m*(-S/2-t),2*m*t)
            # Integral in u=l²: int u/(u+t)^3 du = 1/(2t).
            # The angular delta-contact term is constant after radial integration.
            test("contact",2*m*t*beta(2,1)/t,m)

for m in (F(-1,3),F(1,4)):
    for j in range(1,13):
        bj=F(TR,2)*(-1)**(j-1)*m**(1-2*j)*beta(j+1,j+1)
        test("coefficient",bj,F(TR,2)*(-1)**(j-1)*m**(1-2*j)*
             F(factorial(j)**2,factorial(2*j+1)))
        nextj=-bj/m**2*F((j+1)**2,(2*j+2)*(2*j+3))
        test("coefficient",nextj,F(TR,2)*(-1)**j*m**(-1-2*j)*beta(j+2,j+2))
        if j==2:
            test("coefficient",bj,-F(TR,60)/m**3)
    for x,p2 in product((F(0),F(3,7),F(1,2)),(F(1,81),F(2,11))):
        z=x*(1-x); v=z*p2/m**2
        for j in range(1,9):
            test("finite_remainder", sum((-v)**i for i in range(j))+(-v)**j/(1+v),1/(1+v))
for k in ((1,-2,3,-1),(2,0,0,0),(-1,-1,0,0)):
    for i in range(4):
        test("Ward", sum(k[j]*(dot(k,k)*(i==j)-k[i]*k[j]) for j in range(4)),0)

# At finite torus external grid (2pi/N)*s times a fixed integer ray, recover
# each homogeneous even coefficient by Lagrange interpolation on s² exactly.
def polmul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i in range(len(a)):
        for j in range(len(b)): c[i+j]+=a[i]*b[j]
    return c

for J in range(1,9):
    nodes=[x*x for x in range(J+1)]
    weights=[]
    for x in nodes:
        w=[F(1)]
        for y in nodes:
            if x!=y:
                w=polmul(w,[F(-y,x-y),F(1,x-y)])
        weights.append(w)
    for t in range(J+1):
        for d in range(J+1):
            test("grid_interpolation",sum(w[t]*x**d for w,x in zip(weights,nodes)),int(t==d))

# Sparse conditional product model sanity test. In this finite check the law is
# *fixed* as the coloring varies. Q reads its neighbors, C only its own time.
# An exterior bit changes the one-site conditional *means* and amplitudes.
N=6
pairs=[(u,v) for u in range(N) for v in range(N)]
Ea=(-1,1)
sigs=list(product(Ea,repeat=N))
A={}; B={}
for h in Ea:
    for z in sigs:
        c=[h+(2+h)*v for v in z]
        q=[2*h+c[t]+c[(t-1)%N]+c[(t+1)%N] for t in range(N)]
        A[h,z]=c; B[h,z]=q
def expect(v): return F(sum(v),len(v))
marks=[A,B]
get=lambda ix,key: marks[ix//N][key][ix%N]
def cond_cov(ix,jx,P):
    # Given exterior all h and all z_t (t outside P); xi on P independent.
    S=sorted(set(range(N))-set(P))
    means=[]; residual=[]
    for h,ext in product(Ea,product(Ea,repeat=len(S))):
        keys=[]
        for piv in product(Ea,repeat=len(P)):
            bits=dict(zip(S,ext)); bits.update(zip(P,piv))
            keys.append((h,tuple(bits[i] for i in range(N))))
        u=[get(ix,key) for key in keys]; v=[get(jx,key) for key in keys]
        mx,my=expect(u),expect(v)
        residual.append(expect([a*b for a,b in zip(u,v)])-mx*my)
        means.append((mx,my))
    return expect(residual),expect([a*b for a,b in means])-expect([a for a,_ in means])*expect([b for _,b in means])
for i in (0,N):
    for j in range(2*N):
        rawcov=expect([get(i,k)*get(j,k) for k in A])-expect([get(i,k) for k in A])*expect([get(j,k) for k in A])
        inn=[]
        for clock in range(3):
            kk,res=cond_cov(i,j,(clock,clock+3))
            test("cov_decomposition",kk+res,rawcov);inn.append(kk)
        range_i,range_j=i//N,j//N
        d=min(j%N,N-j%N)
        if d>range_i+range_j:
            test("pivot_support",expect(inn),0)
        if i==0 and j==0:
            test("scalar_contact",expect(inn),F(5,3))
# Rational Gram / differentiated physical clock examples.
for q,c in [((1,2,-1),(3,-1,1)), ((2,-3),(4,-6))]:
    test("crossGram",dot(q,c)**2<=dot(q,q)*dot(c,c),True)
def second_dd(v,z):
    return ((v[2]-v[1])/(z[2]-z[1])-(v[1]-v[0])/(z[1]-z[0]))/(z[2]-z[0])
for a in (F(1,7),F(1,91)):
    z=[F(1),F(4),F(9)]
    for b,c,d in ((1,0,0),(2,5,0),(-2,7,3)):
        vals=[(b+c*a*a*t+d*(a*a*t)**2)/a**2 for t in z]
        test("axial_DD",second_dd(vals,z),a*a*d)
print("PASS: %d exact checks; %s" % (sum(counts.values()),dict(sorted(counts.items()))))
