"""Exact independent Haar degree-two design for connected Wilson tube sectors.

Eight quaternion coordinate axes have exactly the SU(2) Haar degree≤2
moments needed at every independent spatial edge after open-tree gauge fixing.
"""
from fractions import Fraction as F
from functools import reduce
from itertools import product

u = 11
basis = [tuple(int(i == j) for i in range(4)) for j in range(4)]
axes = basis + [tuple(-x for x in z) for z in basis]

def prod(a,b):
    a0,a1,a2,a3=a; b0,b1,b2,b3=b
    return (a0*b0-a1*b1-a2*b2-a3*b3,
            a0*b1+a1*b0-a2*b3+a3*b2,
            a0*b2+a2*b0-a3*b1+a1*b3,
            a0*b3+a3*b0-a1*b2+a2*b1)

def inv(a):
    return (a[0],-a[1],-a[2],-a[3])

def variant(variables,i,x):
    out=[0]*4
    for y in variables:
        z=prod(y,inv(x))[i]
        for j in range(4):out[j]+=z*y[j]
    return tuple(F(z,len(variables)) for z in out)

for i,x in product(range(4),axes):
    assert variant(axes,i,x) == tuple(F(z,4) for z in prod(basis[i],x))
for i in range(1,4):
    assert prod(basis[i],basis[i])==tuple(-z for z in basis[0])

cap_q2=cap_v2=F(0)
for xx in product(axes,repeat=4):
    p=reduce(prod,xx,basis[0]);cap_q2+=p[0]**2;cap_v2+=sum(z*z for z in p[1:])
cap_q2/=len(axes)**4;cap_v2/=len(axes)**4
assert cap_q2==F(1,4) and cap_v2==F(3,4)
for l in (2,11,12,50):
    B=cap_v2*F(1,4)*F(1,4)**(4*l)
    E=-3*cap_q2*F(1,4)*F(1,4)**(4*l)
    assert B==F(3,16)*F(1,4)**(4*l) and E==-B

# Explicit mod-two plaquette incidence on the original N=36 periodic
# lattice. Solve the entire selected surface constraint, not just one
# intended pair of leaves. Identity duplicate solutions are the disjoint
# vector-times-scalar terms whose Haar integral is exactly zero.
N=36
def plus(a,j,k=1):
    v=list(a);v[j]=(v[j]+k)%N
    return tuple(v)
def face(a,i,j):
    return frozenset(((a,i),(a,j),(plus(a,i),j),(plus(a,j),i)))
def leaves(time,i,j):
    a=(time,0,0,0)
    return [face(plus(plus(a,i,-r),j,-s),i,j) for r,s in product((0,1),repeat=2)]
def monomials(h):
    b=(0,0,0,0); q=(h,0,0,0)
    caps=[face(b,1,2),face(q,1,2)]
    sides=[face((k,0,j,0),0,1) for k in range(h) for j in (0,1)]
    sides += [face((k,j,0,0),0,2) for k in range(h) for j in (0,1)]
    first=face(b,0,1)
    last=face((h-1,0,0,0),0,1)
    ele=[p for p in sides if p not in (first,last)]+caps
    return sides,ele,caps,[first,last]
def solve_faces(selected,all_leaves_a,all_leaves_b):
    link_keys={e for f in selected+all_leaves_a+all_leaves_b for e in f}
    v={e:1<<i for i,e in enumerate(sorted(link_keys))}
    masks=lambda l:sum(v[e] for e in l)
    echelon={}
    for i,cell in enumerate(selected):
        a=masks(cell); ids=1<<i
        while a:
            j=a.bit_length()-1
            if j not in echelon:break
            b,k=echelon[j];a^=b;ids^=k
        assert a, "selected faces can have no internal closed surface"
        echelon[j]=(a,ids)
    out=[]
    for l,r in product(all_leaves_a,all_leaves_b):
        a=masks(l)^masks(r);ids=0
        while a:
            j=a.bit_length()-1
            if j not in echelon:break
            b,k=echelon[j];a^=b;ids^=k
        if a==0:
            support={f for i,f in enumerate(selected) if ids>>i&1}
            out.append((l,r,support))
    return out
def curv(time,temporal):
    ps=[(0,j) for j in (1,2,3)] if temporal else [(1,2),(1,3),(2,3)]
    return [f for i,j in ps for f in leaves(time,i,j)]
mag,ele,caps,marked=monomials(u)
assert solve_faces(mag,curv(0,False),curv(u,False))==[(caps[0],caps[-1],set(mag))]
for fam,end,target in [(mag,u,None),(ele,u,marked),(ele,u+1,None)]:
    sol=solve_faces(fam,curv(0,True),curv(end,True))
    conn=[(l,r,ss) for l,r,ss in sol if ss!={l,r}]
    assert conn==([] if target is None else [(target[0],target[1],set(fam))])

# Independent symbolic polynomial coefficient from the inherited
# same-mass current/transported-curvature recurrence. Values are
# arbitrary rationals, not changed physical sources.
for bu,eu,bt,et,bu_a,eu_a in product((F(1,7),F(-2,3),F(0)),repeat=6):
    ca1,ca2=2*(bu+eu),2*(bu-eu) # earlier current B
    cb1,cb2=2*(bt+et),2*(bt-et) # current B at t
    t1,t2=eu,-eu
    d_b,g_b=-ca1/2,ca2/2
    phi1=2*t1-cb1+ca1/2+g_b
    phi2=2*t2-cb2+ca2/2-d_b
    d_a,g_a=-(bu_a+eu_a),bu_a-eu_a
    assert d_a*phi1+g_a*phi2==4*(bu_a*(et-eu)+eu_a*(bt-bu))

S=F(3,16)*F(1,4)**(4*u)
selected_I=-4*S*(-S)
assert selected_I==F(9,2**182)
print("full clover parity selections, 32 exact convolution controls, 4096 cap products, 729 recurrence controls; connected unrestricted I coefficient = 9/2^182")
