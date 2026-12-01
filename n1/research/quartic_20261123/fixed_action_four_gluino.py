"""Exact low-momentum four-gluino coefficient of the current lattice gauge Hessian.

Uses the repository's H_g formula, alpha_s=1/6 and plaquette coefficient 1.
This is a regulator-dependent tree-amplitude mismatch with continuum SYM;
it does not by itself prove a supersymmetry obstruction.
"""
from sympy import I, Matrix, Rational, diff, eye, factorial, kronecker_product, simplify, symbols, zeros
from sympy.physics.matrices import msigma

gamma=tuple(kronecker_product(msigma(2),msigma(j)) for j in (1,2,3))
gamma+=(kronecker_product(msigma(1),eye(2)),)
C=gamma[1]*gamma[3]
p=[Matrix(x) for x in ((1,I,0,0),(1,-I,0,0),(-1,0,I,0),(-1,0,-I,0))]
u=[Matrix(x) for x in ((1,0,0,0),(0,0,0,1),(-I,1,0,0),(0,0,I,1))]
t=[Matrix(x) for x in ((1,0,0),(0,1,0),(1,0,0),(0,1,0))]
assert sum(p,zeros(4,1))==zeros(4,1)
assert Matrix.hstack(*p[:3]).rank()==3
for pi,ui in zip(p,u):
    assert pi.dot(pi)==0
    assert sum((g*x for g,x in zip(gamma,pi)),zeros(4))*ui==zeros(4,1)

def spin_current(i,j):
    out=Matrix([(u[i].T*C*g*u[j])[0] for g in gamma])
    assert simplify((p[i]+p[j]).dot(out))==0
    return out

def current_pair(i,j,k,l):
    color=t[i].cross(t[j]).dot(t[k].cross(t[l]))
    return simplify(color*spin_current(i,j).dot(spin_current(k,l)))

channels=((0,1,2,3,1),(0,2,1,3,-1),(0,3,1,2,1))
data=[]; weighted=0
for i,j,k,l,sign in channels:
    z=(p[i]+p[j]).dot(p[i]+p[j])
    contracted=current_pair(i,j,k,l)
    data.append((z,contracted,sign))
    weighted+=sign*z*contracted
assert data==[(4,-2*I,1),(-2,0,-1),(-2,-2*I,1)]
assert weighted==-4*I

# Exact homogeneous coefficients, retaining arbitrary higher scalar jets.
tau,z,p2,r1,r2=symbols('tau z p2 r1 r2')
cell_squared=1+p2*tau**2
regular=Rational(1,6)+r1*tau+r2*tau**2
Ls=tau**2*z/(cell_squared+tau**2*z*regular)
b=cell_squared/(cell_squared+tau**2*z*regular)
w=3*b**2-2*b**3
filter_coeff=simplify(diff(w**2,tau,4).subs(tau,0)/factorial(4))
plaquette_coeff=simplify(diff(Ls**2,tau,4).subs(tau,0)/factorial(4))
assert filter_coeff==-z**2/6
assert plaquette_coeff==z**2
assert simplify((filter_coeff+plaquette_coeff)/z**2)==Rational(5,6)
tree_difference=simplify(Rational(5,6)*weighted)
assert tree_difference==-10*I/3

# Independent Grassmann expansion of the native lattice counterterm's leading
# Taylor coefficient. Every generator is odd; retain the original source
# convention J_mu^c = epsilon_{acb} chi_a^T C gamma_mu chi_b / 2.
def epsilon(a,b,c):
    if len({a,b,c})<3: return 0
    return 1 if (a,b,c) in ((0,1,2),(1,2,0),(2,0,1)) else -1

def times(left,right):
    out={}
    for a,x in left.items():
        for b,y in right.items():
            if a&b: continue
            sign=(-1)**sum((b&((1<<j)-1)).bit_count() for j in range(4) if a&(1<<j))
            out[a|b]=out.get(a|b,0)+sign*x*y
    return {mask:simplify(v) for mask,v in out.items() if simplify(v)!=0}

def sum_polys(*items):
    out={}
    for item in items:
        for mask,value in item.items(): out[mask]=out.get(mask,0)+value
    return {mask:simplify(v) for mask,v in out.items() if simplify(v)!=0}

def scaled(item,c): return {mask:c*v for mask,v in item.items()}

psi=[[{1<<leg:t[leg][c]*u[leg][a] for leg in range(4) if t[leg][c]*u[leg][a]!=0} for a in range(4)] for c in range(3)]
current=[[{} for c in range(3)] for mu in range(4)]
for mu in range(4):
    for c in range(3):
        terms=[]
        for a in range(3):
            for b in range(3):
                for i in range(4):
                    for j in range(4):
                        coefficient=Rational(1,2)*epsilon(a,c,b)*(C*gamma[mu])[i,j]
                        if coefficient: terms.append(scaled(times(psi[a][i],psi[b][j]),coefficient))
        current[mu][c]=sum_polys(*terms)

native=[]
for mu in range(4):
    for c in range(3):
        laplacian={}
        for mask,value in current[mu][c].items():
            pair_momentum=sum((p[j] for j in range(4) if mask&(1<<j)),zeros(4,1))
            laplacian[mask]=pair_momentum.dot(pair_momentum)*value
        native.append(scaled(times(current[mu][c],laplacian),-Rational(5,12)))
native_coefficient=simplify(sum_polys(*native).get(15,0))
assert native_coefficient==10*I/3
assert simplify(tree_difference+native_coefficient)==0
print('Three channels (pair momentum squared, current contraction, Grassmann sign):',data)
print('Degree-six gauge Hessian coefficient = (5/6)*(p^2)^2*T(p).')
print('Exact tau^2 coefficient in lattice-minus-continuum four-gluino tree functional =',tree_difference)
print('Native gauge-covariant counterterm -5/12 <J,L_s,U J>, independently Grassmann-expanded:',native_coefficient)
