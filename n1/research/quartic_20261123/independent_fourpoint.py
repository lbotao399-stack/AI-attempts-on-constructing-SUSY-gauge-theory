"""Exact four-independent-leg N=1 SU(2) stationary-block Ward calculation.

This is a Fourier-space tensor check of continuum SYM and Gaussian stationary
blocking. It is not a claim that the repository's fixed lattice action equals
the stationary action. Gaussian blocking of each retained continuum mode is
used here to make every resolvent entry rational; no momentum integral or
low-momentum approximation is used in the checks.
"""

from functools import lru_cache
from itertools import product
from sympy import I, Matrix, eye, kronecker_product, zeros, sympify
from sympy.polys.domains import QQ_I
from sympy.physics.matrices import msigma

GAMMA_S = tuple(kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3))
GAMMA_S += (kronecker_product(msigma(1), eye(2)),)
C_S = GAMMA_S[1] * GAMMA_S[3]
def gauss(x):
    return QQ_I.from_sympy(sympify(x))
ZERO, ONE, II = gauss(0), gauss(1), gauss(I)
GAMMA = tuple(tuple(tuple(gauss(m[i,j]) for j in range(4)) for i in range(4)) for m in GAMMA_S)
C = tuple(tuple(gauss(C_S[i,j]) for j in range(4)) for i in range(4))
CG = tuple(tuple(tuple(gauss((C_S*m)[i,j]) for j in range(4)) for i in range(4)) for m in GAMMA_S)
COMM = tuple(tuple(tuple(tuple(gauss((GAMMA_S[mu]*GAMMA_S[nu]-GAMMA_S[nu]*GAMMA_S[mu])[i,j])/4 for j in range(4)) for i in range(4)) for nu in range(4)) for mu in range(4))
MOMENTA = ((1,2,0,-1),(-2,1,3,0),(0,-1,2,1),(1,-2,-5,0))
ODD_MASK = 0

@lru_cache(None)
def momentum(mask):
    return tuple(sum(MOMENTA[i][mu] for i in range(4) if mask & (1<<i)) for mu in range(4))

@lru_cache(None)
def degree(mask):
    return (mask&15).bit_count()

def add(*ps):
    out={}
    for p in ps:
        for m,v in p.items():
            out[m]=out.get(m,ZERO)+v
    return {m:v for m,v in out.items() if v}

def scale(p,c):
    return {m:v*c for m,v in p.items() if v*c}

def mul(p,q,max_degree=4):
    out={}
    for m,a in p.items():
        for n,b in q.items():
            if m&n or degree(m|n)>max_degree: continue
            om,on=m&ODD_MASK,n&ODD_MASK
            inversions=sum((on&((1<<i)-1)).bit_count() for i in range(5) if om&(1<<i))
            v=a*b*((-1)**inversions)
            out[m|n]=out.get(m|n,ZERO)+v
    return {m:v for m,v in out.items() if v}

def derivative(p,mu):
    return {m:v*II*momentum(m)[mu] for m,v in p.items() if momentum(m)[mu]}

def homogeneous(p,n):
    return {m:v for m,v in p.items() if degree(m)==n}

def veczero(n): return [{} for _ in range(n)]
def matrixzero(n,m): return [[{} for _ in range(m)] for _ in range(n)]
def plus(a,b): return [[add(x,y) for x,y in zip(ar,br)] for ar,br in zip(a,b)]
def homog(a,n): return [[homogeneous(x,n) for x in row] for row in a]

EPS = tuple((a,b,c,1 if (a,b,c) in ((0,1,2),(1,2,0),(2,0,1)) else -1) for a,b,c in product(range(3),repeat=3) if len({a,b,c})==3)

def bracket(a,b):
    out=veczero(3)
    for i,j,k,e in EPS:
        out[k]=add(out[k],scale(mul(a[i],b[j]),gauss(e)))
    return out

def curvature(a):
    return [[ [add(derivative(a[nu][c],mu),scale(derivative(a[mu][c],nu),-ONE),bracket(a[mu],a[nu])[c]) for c in range(3)] for nu in range(4)] for mu in range(4)]

def gauge_euler(a):
    f=curvature(a)
    out=matrixzero(4,3)
    for mu in range(4):
        for nu in range(4):
            com=bracket(a[nu],f[nu][mu])
            for c in range(3):
                out[mu][c]=add(out[mu][c],scale(add(derivative(f[nu][mu][c],nu),com[c]),-ONE))
    return out

def dirac(a,psi,only_interaction=False):
    out=matrixzero(3,4)
    for mu in range(4):
        for j in range(4):
            b=bracket(a[mu],[psi[c][j] for c in range(3)])
            for c in range(3):
                v=b[c] if only_interaction else add(derivative(psi[c][j],mu),b[c])
                for i in range(4):
                    out[c][i]=add(out[c][i],scale(v,GAMMA[mu][i][j]))
    return out

def current(psi):
    out=matrixzero(4,3)
    # (ad T_c)_{ab}=epsilon_{cba}; differentiation of psi^T C D psi / 2.
    for c,b,a,e in EPS:
        for mu in range(4):
            v={}
            for i,j in product(range(4),repeat=2):
                v=add(v,scale(mul(psi[a][i],psi[b][j]),CG[mu][i][j]*gauss(e)/2))
            out[mu][c]=add(out[mu][c],v)
    return out

def supersymmetry(a,psi,xi):
    ra=matrixzero(4,3); rp=matrixzero(3,4)
    for mu,c,i in product(range(4),range(3),range(4)):
        ra[mu][c]=add(ra[mu][c],scale(mul(psi[c][i],{16:ONE}),-CG[mu][i][xi]))
    f=curvature(a)
    for c,i,mu,nu in product(range(3),range(4),range(4),range(4)):
        rp[c][i]=add(rp[c][i],scale(mul(f[mu][nu][c],{16:ONE}),-COMM[mu][nu][i][xi]))
    return ra,rp

def pair_boson(a,b):
    return add(*(mul(x,y) for row,other in zip(a,b) for x,y in zip(row,other)))

def pair_majorana(a,b):
    return add(*(scale(mul(a[c][i],b[c][j]),C[i][j]) for c,i,j in product(range(3),range(4),range(4))))

@lru_cache(None)
def inverse_b(mask):
    p=Matrix(momentum(mask)); z=p.dot(p)
    m=((z+6)*eye(4)-p*p.T).inv()
    return tuple(tuple(gauss(m[i,j]) for j in range(4)) for i in range(4))

@lru_cache(None)
def inverse_f(mask):
    p=momentum(mask)
    m=(2*eye(4)+I*sum((GAMMA_S[j]*p[j] for j in range(4)),zeros(4))).inv()
    return tuple(tuple(gauss(m[i,j]) for j in range(4)) for i in range(4))

def solve_b(source):
    out=matrixzero(4,3)
    for mu,c,nu in product(range(4),range(3),range(4)):
        for m,v in source[nu][c].items():
            out[mu][c]=add(out[mu][c],{m:inverse_b(m)[mu][nu]*v})
    return out

def solve_f(source):
    out=matrixzero(3,4)
    for c,i,j in product(range(3),range(4),range(4)):
        for m,v in source[c][j].items():
            out[c][i]=add(out[c][i],{m:inverse_f(m)[i][j]*v})
    return out

def rescale(a,c): return [[scale(v,c) for v in row] for row in a]

def external(kind):
    global ODD_MASK
    ODD_MASK=16+sum(1<<i for i,k in enumerate(kind) if k=='f')
    # Independent, deliberately nonsparse color/spin/polarization vectors.
    colors=((1,2,-1),(2,-1,1),(-1,1,2),(1,-2,3))
    polar=((1,0,2,-1),(-1,2,1,0),(2,-1,0,1),(1,3,-2,1))
    a=matrixzero(4,3); psi=matrixzero(3,4)
    for leg,k in enumerate(kind):
        for c,j in product(range(3),range(4)):
            v={1<<leg:gauss(colors[leg][c]*polar[leg][j])}
            if k=='a': a[j][c]=add(a[j][c],v)
            else: psi[c][j]=add(psi[c][j],v)
    return a,psi

def check_continuum(kind):
    a,psi=external(kind)
    gauge=plus(gauge_euler(a),current(psi))
    # Variation is psi^T C D(delta psi), not (D psi)^T C delta psi;
    # integration by parts and Majorana transpose equate the two forms.
    values=[]
    for xi in range(4):
        ra,rp=supersymmetry(a,psi,xi)
        w=add(pair_boson(gauge,ra),pair_majorana(psi,dirac(a,rp)))
        values.append(w.get(31,ZERO))
    assert values==[ZERO]*4,(kind,values)

def stationary(kind):
    A,chi=external(kind)
    a=solve_b(rescale(A,gauss(6)))
    psi=solve_f(rescale(chi,gauss(2)))
    orders=[(a,psi)]
    for n in (2,3):
        sa=homog(plus(gauge_euler(a),current(psi)),n)
        sp=homog(dirac(a,psi,only_interaction=True),n)
        an=solve_b(rescale(sa,-ONE)); pn=solve_f(rescale(sp,-ONE))
        a=plus(a,an); psi=plus(psi,pn); orders.append((an,pn))
    return A,chi,a,psi,orders

def check_stationary_ward(kind):
    A,chi,a,psi,orders=stationary(kind)
    ea=rescale(plus(A,rescale(a,-ONE)),gauss(6))
    ep=rescale(plus(chi,rescale(psi,-ONE)),gauss(2))
    outputs=[]
    for xi in range(4):
        ra,rp=supersymmetry(a,psi,xi)
        terms=[]
        # E_(3)R_(1), E_(2)R_(2), E_(1)R_(3): delta0 S4, delta1 S3, delta2 S2.
        for e,r in ((3,1),(2,2),(1,3)):
            w=add(pair_boson(homog(ea,e),homog(ra,r)),pair_majorana(homog(ep,e),homog(rp,r)))
            terms.append(w.get(31,ZERO))
        assert sum(terms,ZERO)==ZERO,(kind,xi,[QQ_I.to_sympy(x) for x in terms])
        outputs.append(terms)
    return outputs

if __name__=='__main__':
    for kind in ('aaaf','afff'):
        check_continuum(kind)
        out=check_stationary_ward(kind)
        print(kind, 'continuum Ward and stationary quartic Ward passed for all four SUSY spin components')
        print('xi=0 exact three terms:',[QQ_I.to_sympy(x) for x in out[0]])
