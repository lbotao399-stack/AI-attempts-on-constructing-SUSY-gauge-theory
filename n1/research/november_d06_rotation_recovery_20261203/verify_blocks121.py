from fractions import Fraction as F
from itertools import product
from random import Random

a,q,d=F(199,200),F(19,20),F(43,100)
B=F(11,270);L=F(2,81);c=2*F(101,100)**3;eta=F(1,500);cp=c+eta
rstar=2*B*q/a
h=a*q*d-L
assert h>F(3,8) and h>cp*d*d
assert a*a/(4*B)>cp and 0<rstar<d
assert a*q*rstar-L>cp*rstar*rstar
for k in range(431):
    r=F(k,1000)
    rate=a*a*r*r/(4*B) if r<=rstar else a*q*r-L
    assert rate>=cp*r*r

# Genuine stored links in finite cubic space. Each (base,direction) has four
# actual spatial plaquette incidences, with all links positive-oriented.
N=5
verts=list(product(range(N),repeat=3))
def plus(x,i):
    y=list(x); y[i]=(y[i]+1)%N; return tuple(y)
edges=[(x,i) for x in verts for i in range(3)]
faces=[frozenset(((x,i),(plus(x,i),j),(plus(x,j),i),(x,j))) for x in verts for i in range(3) for j in range(i+1,3)]
assert all(sum(e in f for f in faces)==4 for e in edges)
rng=Random(121)
ncheck=0
for trial in range(120):
    active=set(rng.sample(edges,1+trial%40))
    # Connected components under common-plaquette graph.
    comp={e:{e} for e in active}
    for f in faces:
        touch=list(f&active)
        if touch:
            u=set().union(*(comp[e] for e in touch))
            for e in u:comp[e]=u
    # Ensure no two components ever enter same face.
    comps=set(frozenset(s) for s in comp.values())
    assert all(len({frozenset(comp[e]) for e in f&active})<=1 for f in faces)
    w={e:F(rng.randrange(1,51),100) for e in active}
    H=sum(sum(w[e] for e in f&active)**2 for f in faces)
    rhs=4*sum(sum(w[e] for e in b)**2 for b in comps)
    assert H<=rhs;ncheck+=1
    # arbitrary per-edge small polar displacement perturbation.
    perturb={e:F(rng.randrange(-5,6),100) for e in active}
    H2=sum(sum(w[e]+perturb[e] for e in f&active)**2 for f in faces)
    S2=sum(sum(perturb[e] for e in f&active)**2 for f in faces)
    assert H2<=F(101,100)*H+101*S2
    assert S2<=16*sum(t*t for t in perturb.values())
    ncheck+=2
# Independent finite auxiliary product law on overlapping actual faces:
# compare fourth powers to avoid irrational roots, all probabilities rational.
nh=0
for trial in range(32):
    active=list(rng.sample(edges,3+trial%4))
    Fs=[tuple(i for i,e in enumerate(active) if e in p) for p in faces]
    Fs=[p for p in Fs if p]
    tabs=[{x:F(1+rng.randrange(0,7),3) for x in product((0,1),repeat=len(p))} for p in Fs]
    mean=F()
    for x in product((0,1),repeat=len(active)):
        f=F(1)
        for p,tab in zip(Fs,tabs):f*=tab[tuple(x[i] for i in p)]
        mean+=f/2**len(active)
    upper=F(1)
    for p,tab in zip(Fs,tabs):upper*=sum(v**4 for v in tab.values())/2**len(p)
    assert mean**4<=upper;nh+=1
# A connected transverse chain of parallel links, local count 2 beta/60.
chain=[((0,j,0),0) for j in range(3)]
assert sum(all(e in f for e in chain[:2]) for f in faces)>0
assert sum(all(e in f for e in chain[1:]) for f in faces)>0
assert max(sum(e in f for e in chain) for f in faces)==2
assert F(2,60)<=F(1,27)<F(3,60)
assert 4*F(1,2)*F(101,100)**3==c
# Exact paired mixed box signs on noncommuting 2x2 polynomial matrices,
# using rational coefficients and monomial integrals.
import sympy as s
x,y=s.symbols('x y')
A=s.Matrix([[1+x,x*y],[y,1-y]])
Bmat=s.Matrix([[y,1+x],[-x,2-y+x*y]])
C=A*Bmat
for z1,z2 in product(range(1,7),repeat=2):
    box=(C.subs({x:z1,y:z2})-C.subs({x:-z1,y:z2})-C.subs({x:z1,y:-z2})+C.subs({x:-z1,y:-z2}))/4
    rhs=s.integrate(s.integrate(C.diff(x).diff(y),(x,-z1,z1)),(y,-z2,z2))/4
    assert s.simplify(box-rhs)==s.zeros(2); ncheck+=1
print(f"PASS 431 exact optimized rate guards, {ncheck} incidence/Young/paired noncommutative box checks; h*={h}; constant near margin {h-cp*d*d}; {nh} exact overlapping-face generalized Hölder fixtures")
