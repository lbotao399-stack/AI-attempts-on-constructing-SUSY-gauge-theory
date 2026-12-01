"""First nonlinear on-shell closure, differentiated through the stationary map."""
import importlib.util
from itertools import product
from pathlib import Path
from sympy import I
spec=importlib.util.spec_from_file_location('root_check',Path(__file__).resolve().with_name('sym_quartic.py'))
m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)

def tag(field,bit):
    return [[{mask|bit:v for mask,v in p.items()} for p in row] for row in field]

def extract(field,bit):
    return [[{mask^bit:v for mask,v in p.items() if mask&bit} for p in row] for row in field]

def subtract(a,b): return m.field_add(a,m.field_scale(b,-1))
def truncated(a):
    return [[{mask:v for mask,v in p.items() if (mask&15).bit_count()<=2} for p in row] for row in a]

alg=m.Algebra([(1,I,0,0),(1,-I,0,0),(0,0,0,0),(0,0,0,0)],2|16|32)
A,chi=m.empty_field(),m.empty_field()
A[0][2][1]=m.ONE
chi[1][3][2]=m.ONE
# Solve the degree-two physical Dirac equation at k=(2,0,0,0).
_,source=m.nonlinear_equations(alg,A,chi)
for c,i,j in product(range(3),range(4),range(4)):
    value=m.II*m.G[0][i][j]*source[c][j].get(3,m.ZERO)/2
    if value: chi[c][i][3]=value

def equations(a,psi):
    eg,ef=m.nonlinear_equations(alg,a,psi)
    for c,i in product(range(3),range(4)):
        for mask in set().union(*(a[c][j] for j in range(4))):
            p=alg.momentum(mask); z=sum((x*x for x in p),m.ZERO)
            v=z*a[c][i].get(mask,m.ZERO)-p[i]*sum((p[j]*a[c][j].get(mask,m.ZERO) for j in range(4)),m.ZERO)
            eg[c][i]=m.add(eg[c][i],{mask:v})
        for mask in set().union(*(psi[c][j] for j in range(4))):
            p=alg.momentum(mask)
            v=m.II*sum((p[mu]*m.G[mu][i][j]*psi[c][j].get(mask,m.ZERO) for mu,j in product(range(4),repeat=2)),m.ZERO)
            ef[c][i]=m.add(ef[c][i],{mask:v})
    return truncated(eg),truncated(ef)

assert equations(A,chi)==(m.empty_field(),m.empty_field())
a,psi=m.stationary(alg,A,chi,order=2)
assert truncated(subtract(a,A))==m.empty_field()
assert truncated(subtract(psi,chi))==m.empty_field()

xi=[m.ONE,m.ZERO,m.ZERO,m.ZERO]
zeta=[m.ZERO,m.ZERO,m.ZERO,m.ONE]

def compose(first,firstbit,second,secondbit):
    da,dp=m.supersymmetry(alg,a,psi,first,firstbit)
    ta=m.field_add(A,tag(da,64)); tp=m.field_add(chi,tag(dp,64))
    sa,sp=m.stationary(alg,ta,tp,order=2)
    ra,rp=m.supersymmetry(alg,sa,sp,second,secondbit)
    return truncated(extract(ra,64)),truncated(extract(rp,64))

first=compose(xi,16,zeta,32); second=compose(zeta,32,xi,16)
comm=tuple(subtract(x,y) for x,y in zip(first,second))
f=m.curvature(alg,a)
vg=m.empty_field(); vf=m.empty_field()
for mu in range(4):
    # 2 zeta^T C gamma_mu xi, with zeta eta_2 before xi eta_1.
    v={48:-2*sum((zeta[i]*m.CG[mu][i][j]*xi[j] for i,j in product(range(4),repeat=2)),m.ZERO)}
    for c,nu in product(range(3),range(4)):
        vg[c][nu]=m.add(vg[c][nu],alg.mul(v,f[c][mu][nu]))
    for c,j in product(range(3),range(4)):
        cov=m.add(alg.derivative(psi[c][j],mu),*(m.scale(alg.mul(a[b][mu],psi[d][j]),m.epsilon(c,b,d)) for b,d in product(range(3),repeat=2) if m.epsilon(c,b,d)))
        vf[c][j]=m.add(vf[c][j],alg.mul(v,cov))

print('commutator gauge:',[[{k:m.show(v) for k,v in p.items()} for p in row] for row in comm[0]])
print('commutator fermion:',[[{k:m.show(v) for k,v in p.items()} for p in row] for row in comm[1]])
assert truncated(subtract(comm[0],vg))==m.empty_field(),('gauge',comm[0],vg)
assert truncated(subtract(comm[1],vf))==m.empty_field(),('fermion',comm[1],vf)
print('First nonlinear on-shell closure passed: the differentiated stationary supercharges give gauge-covariant translation through degree two.')
