"""Exact polarized N=1 SU(2) tree-level stationary blocking.

This is a momentum-tensor control of the continuum SYM vertices.  The block
map is identity in the tested finite momentum sector, with width 1/2.
It is not a discretization of Craig's connection reconstruction.
"""

from itertools import combinations, product
from sympy import I, Matrix, eye, kronecker_product
from sympy.physics.matrices import msigma
from sympy.polys.domains import QQ_I


Q = QQ_I
ZERO = Q.zero
ONE = Q.one
II = Q.convert(I)
HALF = Q(1, 0) / 2
GAMMA = tuple(kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3))
GAMMA += (kronecker_product(msigma(1), eye(2)),)
C_SYM = GAMMA[1] * GAMMA[3]
C = tuple(tuple(Q.convert(C_SYM[i,j]) for j in range(4)) for i in range(4))
G = tuple(tuple(tuple(Q.convert(m[i,j]) for j in range(4)) for i in range(4)) for m in GAMMA)
CG = tuple(tuple(tuple(Q.convert((C_SYM*m)[i,j]) for j in range(4)) for i in range(4)) for m in GAMMA)


class Algebra:
    def __init__(self, momenta, odd_mask):
        self.momenta = [tuple(Q.convert(x) for x in p) for p in momenta]
        self.odd_mask = odd_mask
        self.signs = {}
        self.momentum_cache = {}
        self.gauge_inverse_cache = {}
        self.spin_inverse_cache = {}

    def mul(self, a, b):
        out = {}
        for left, x in a.items():
            for right, y in b.items():
                if left & right:
                    continue
                pair = (left, right)
                sign = self.signs.get(pair)
                if sign is None:
                    inversions = 0
                    mask = left & self.odd_mask
                    while mask:
                        bit = mask & -mask
                        inversions += ((right & self.odd_mask) & (bit-1)).bit_count()
                        mask -= bit
                    sign = -1 if inversions & 1 else 1
                    self.signs[pair] = sign
                key = left | right
                out[key] = out.get(key, ZERO) + sign*x*y
        return {m:v for m,v in out.items() if v}

    def momentum(self, mask):
        external = mask & 15
        if external not in self.momentum_cache:
            self.momentum_cache[external] = tuple(sum((p[mu] for i,p in enumerate(self.momenta) if external & (1 << i)), ZERO) for mu in range(4))
        return self.momentum_cache[external]

    def derivative(self, poly, mu):
        return {m:II*self.momentum(m)[mu]*v for m,v in poly.items() if self.momentum(m)[mu]}

    def inverse(self, field, fermion=False):
        result = empty_field()
        for color in range(3):
            masks = set().union(*(field[color][mu] for mu in range(4)))
            for mask in masks:
                p = self.momentum(mask)
                z = sum((x*x for x in p), ZERO)
                if fermion:
                    # (2+i slash p)^(-1)=(2-i slash p)/(4+p^2).
                    mat = [[((2 if i==j else 0)-II*sum((p[mu]*G[mu][i][j] for mu in range(4)), ZERO))/(4+z) for j in range(4)] for i in range(4)]
                else:
                    # (p^2 I-p p^T+2 I)^(-1).
                    mat = [[((1 if i==j else 0)+p[i]*p[j]/2)/(2+z) for j in range(4)] for i in range(4)]
                for i in range(4):
                    value = sum((mat[i][j]*field[color][j].get(mask,ZERO) for j in range(4)), ZERO)
                    if value:
                        result[color][i][mask] = value
        return result


def add(*polys):
    out = {}
    for poly in polys:
        for mask,value in poly.items():
            out[mask] = out.get(mask,ZERO)+value
    return {m:v for m,v in out.items() if v}


def scale(poly, value):
    return {m:value*v for m,v in poly.items() if value*v}


def empty_field():
    return [[{} for _ in range(4)] for _ in range(3)]


def field_add(*fields):
    return [[add(*(f[c][mu] for f in fields)) for mu in range(4)] for c in range(3)]


def field_scale(field,value):
    return [[scale(poly,value) for poly in row] for row in field]


def homogeneous(field,degree):
    return [[{m:v for m,v in poly.items() if (m&15).bit_count()==degree} for poly in row] for row in field]


def epsilon(a,b,c):
    if len({a,b,c})<3:
        return 0
    return 1 if (a,b,c) in ((0,1,2),(1,2,0),(2,0,1)) else -1


def curvature(alg,a):
    result = [[[{} for _ in range(4)] for _ in range(4)] for _ in range(3)]
    for c,mu,nu in product(range(3),range(4),range(4)):
        result[c][mu][nu] = add(alg.derivative(a[c][nu],mu),scale(alg.derivative(a[c][mu],nu),-1),*(scale(alg.mul(a[b][mu],a[d][nu]),epsilon(c,b,d)) for b,d in product(range(3),repeat=2) if epsilon(c,b,d)))
    return result


def nonlinear_equations(alg,a,psi):
    """Gradients: E_a with linear Maxwell term removed; C^(-1) E_psi."""
    f = curvature(alg,a)
    boson = empty_field()
    fermion = empty_field()
    for c,mu in product(range(3),range(4)):
        terms=[]
        for nu in range(4):
            # derivative of [a_mu,a_nu]
            for b,d in product(range(3),repeat=2):
                sign=epsilon(c,b,d)
                if sign:
                    terms.append(scale(alg.derivative(alg.mul(a[b][mu],a[d][nu]),nu),sign))
                    terms.append(scale(alg.mul(a[b][nu],f[d][mu][nu]),sign))
        for b,d,i,j in product(range(3),range(3),range(4),range(4)):
            sign=epsilon(b,c,d)
            if sign and CG[mu][i][j]:
                terms.append(scale(alg.mul(psi[b][i],psi[d][j]),HALF*sign*CG[mu][i][j]))
        boson[c][mu]=add(*terms)
    for c,i,b,d,mu,j in product(range(3),range(4),range(3),range(3),range(4),range(4)):
        sign=epsilon(c,b,d)
        if sign and G[mu][i][j]:
            fermion[c][i]=add(fermion[c][i],scale(alg.mul(a[b][mu],psi[d][j]),sign*G[mu][i][j]))
    return boson,fermion


def stationary(alg,A,chi,order=3):
    a=field_scale(alg.inverse(A),2)
    psi=field_scale(alg.inverse(chi,True),2)
    for degree in range(2,order+1):
        eg,ef=nonlinear_equations(alg,a,psi)
        a=field_add(a,field_scale(alg.inverse(homogeneous(eg,degree)),-1))
        psi=field_add(psi,field_scale(alg.inverse(homogeneous(ef,degree),True),-1))
    return a,psi


def supersymmetry(alg,a,psi,spinor,eta_bit=16):
    """The even variation δ_xi, with odd xi=eta*spinor ordered at right."""
    eta={eta_bit:ONE}
    da=empty_field()
    dpsi=empty_field()
    f=curvature(alg,a)
    for c,mu,i,j in product(range(3),range(4),range(4),range(4)):
        if CG[mu][i][j] and spinor[j]:
            da[c][mu]=add(da[c][mu],scale(alg.mul(psi[c][i],eta),-CG[mu][i][j]*spinor[j]))
    for mu,nu in combinations(range(4),2):
        gg=GAMMA[mu]*GAMMA[nu]
        for c,i,j in product(range(3),range(4),range(4)):
            v=Q.convert(gg[i,j])*spinor[j]
            if v:
                dpsi[c][i]=add(dpsi[c][i],scale(alg.mul(f[c][mu][nu],eta),-v))
    return da,dpsi


def ward_pairing(alg,eg,ef,da,dpsi):
    terms=[]
    for c,mu in product(range(3),range(4)):
        terms.append(alg.mul(eg[c][mu],da[c][mu]))
    for c,i,j in product(range(3),range(4),range(4)):
        if C[i][j]:
            terms.append(scale(alg.mul(dpsi[c][i],ef[c][j]),C[i][j]))
    return add(*terms)


def action(alg,a,psi):
    f=curvature(alg,a)
    terms=[]
    for c in range(3):
        for mu,nu in combinations(range(4),2):
            terms.append(scale(alg.mul(f[c][mu][nu],f[c][mu][nu]),HALF))
    for c,i,j,mu in product(range(3),range(4),range(4),range(4)):
        if CG[mu][i][j]:
            cov=add(alg.derivative(psi[c][j],mu),*(scale(alg.mul(a[b][mu],psi[d][j]),epsilon(c,b,d)) for b,d in product(range(3),repeat=2) if epsilon(c,b,d)))
            terms.append(scale(alg.mul(psi[c][i],cov),HALF*CG[mu][i][j]))
    return add(*terms)


def blocked_action(alg,A,chi,a,psi):
    ba=field_add(A,field_scale(a,-1))
    bf=field_add(chi,field_scale(psi,-1))
    terms=[action(alg,a,psi)]
    for c,mu in product(range(3),range(4)):
        terms.append(alg.mul(ba[c][mu],ba[c][mu]))
    for c,i,j in product(range(3),range(4),range(4)):
        if C[i][j]:
            terms.append(scale(alg.mul(bf[c][i],bf[c][j]),C[i][j]))
    return add(*terms)


def four_gluino_action(alg,chi):
    psi=field_scale(alg.inverse(chi,True),2)
    current,_=nonlinear_equations(alg,empty_field(),psi)
    gauge_response=field_scale(alg.inverse(current),-1)
    return scale(add(*(alg.mul(current[c][mu],gauge_response[c][mu]) for c,mu in product(range(3),range(4)))),HALF)


def fixtures(fermions,seed=0):
    # Three independent momenta; fourth fixed only by total conservation.
    momenta=[(1,0,1,0),(0,1,-1,1),(1,-1,0,2),(-2,0,0,-3)]
    odd_mask=sum(1<<j for j in fermions)|16
    alg=Algebra(momenta,odd_mask)
    A,chi=empty_field(),empty_field()
    for leg in range(4):
        field=chi if leg in fermions else A
        # Exact general spin and color polarizations, no on-shell restriction.
        for c,mu in product(range(3),range(4)):
            value=((leg+1)*(c+2)+(mu+1)*(seed+2)+leg*mu+seed*c)%7-3
            if value:
                field[c][mu][1<<leg]=Q.convert(value)
    return alg,A,chi


def show(value):
    return str(Q.to_sympy(value))


def main():
    results=[]
    # All four choices of the gluino leg and of the gauge leg.
    for fermions in [(j,) for j in range(4)]+[tuple(j for j in range(4) if j!=g) for g in range(4)]:
        alg,A,chi=fixtures(fermions)
        a,psi=stationary(alg,A,chi)
        eg,ef=field_scale(field_add(A,field_scale(a,-1)),2),field_scale(field_add(chi,field_scale(psi,-1)),2)
        da,dpsi=supersymmetry(alg,a,psi,[ONE,2*ONE,-ONE,3*ONE])
        values=[]
        for action_degree,variation_degree in ((4,1),(3,2),(2,3)):
            residual=ward_pairing(alg,homogeneous(eg,action_degree-1),homogeneous(ef,action_degree-1),homogeneous(da,variation_degree),homogeneous(dpsi,variation_degree))
            values.append(residual.get(31,ZERO))
        assert sum(values,ZERO)==ZERO,(fermions,[show(v) for v in values])
        results.append((fermions,values))
        print('gluino legs',fermions,'quartic Ward contributions',[show(v) for v in values],flush=True)
        if len(fermions)==3:
            dchi=homogeneous(dpsi,1)
            # Differentiate only the four-gluino term under the linear charge.
            trial=field_add(chi,[[{m|32:v for m,v in p.items()} for p in row] for row in dchi])
            missing=four_gluino_action(alg,trial).get(63,ZERO)
            assert missing!=ZERO
            print('without generated four-gluino term, Ward residual =',show(-missing),flush=True)
    for fermions in ((),(0,1),(0,1,2,3)):
        alg,A,chi=fixtures(fermions,1)
        a,psi=stationary(alg,A,chi)
        actual=blocked_action(alg,A,chi,a,psi).get(15,ZERO)
        a1,psi1=homogeneous(a,1),homogeneous(psi,1)
        jg,jf=nonlinear_equations(alg,a1,psi1)
        jg,jf=homogeneous(jg,2),homogeneous(jf,2)
        a2,psi2=homogeneous(a,2),homogeneous(psi,2)
        contact=action(alg,a1,psi1).get(15,ZERO)
        exchange=scale(ward_pairing(alg,jg,jf,a2,psi2),HALF).get(15,ZERO)
        assert actual==contact+exchange,(fermions,show(actual),show(contact+exchange))
        if len(fermions)==4:
            assert actual==four_gluino_action(alg,chi).get(15,ZERO)
            assert actual!=ZERO
        print('quartic action, gluino legs',fermions,'contact',show(contact),'exchange',show(exchange),'sum',show(actual),flush=True)
    print('All eight polarized quartic Ward identities and all three action sectors passed exactly.',flush=True)


if __name__=='__main__':
    main()
