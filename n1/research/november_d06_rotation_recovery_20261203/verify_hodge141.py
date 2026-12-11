"""Exact finite guards, not a uniform Wilson mixing estimate. Python stdlib."""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from math import factorial
from pathlib import Path
here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
src=here.parent/'r140_leads'/'replay_repo'/scope
pins={
'hodge140.md':'14ef665f9fa9043de0063f0fdf6adea6184abf99',
'quotient_clock140.md':'bf0508cd7d4ee77ab4ee84146f989119e38eb318',
'hodge139.md':'7951a9720f66e1c92a2437038609ba90fe35262b',
'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767',
'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424'}
for p,h in pins.items():
    bb=next(q for q in [here/p,src/p] if q.is_file()).read_bytes()
    assert sha1(b'blob '+str(len(bb)).encode()+b'\0'+bb).hexdigest()==h

# Exact Gaussian-integer fourth roots and vector operations (no float arithmetic).
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def times(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def star(a):return a[0],-a[1]
def norm2(a):return a[0]**2+a[1]**2
def sums(xs):
    q=(0,0)
    for x in xs:q=plus(q,x)
    return q
root=((1,0),(0,1),(-1,0),(0,-1))
# Wilson gauge action flat Hessian, for a single SU(2) unit Lie direction,
# E=sum(1-cos F): d²E=sum (dA)². In complexified Fourier coordinates this is
# <A,(|D|² I−D D*)A> where D_i=e^(ik_i)−1. Same normalization on both sides.
nw=0
for k in product(range(4),repeat=4):
    d=[plus(root[i],(-1,0)) for i in k]; dn=sum(map(norm2,d))
    for a in [[(1,2),(3,-1),(0,2),(-2,-3)],d,[root[(i+1)%4] for i in k]]:
        pla=sum(norm2(plus(times(d[i],a[j]),neg(times(d[j],a[i]))))
                for i in range(4) for j in range(i))
        da=sums(times(star(x),y) for x,y in zip(d,a))
        ha=[plus(times((dn,0),y),neg(times(x,da))) for x,y in zip(d,a)]
        assert sums(times(star(x),y) for x,y in zip(a,ha))==(pla,0)
        assert pla>=0
        nw+=1

# Nontrivial random-field translation toy fiber, no substitution for Wilson.
# Coordinate x in Z/4 and hidden environment j in Z/4, (tau_x u)(j)=u(j+x).
# Hessian of an equivariant variable-conductance action, anchored output.
nf=0
for k in range(4):
    for geom in range(1,5):
        def u(j):return ((j%4+1)**2,1-j%4)
        def c(j):return 2+(geom*(j%4)**2+2*j)%7
        def z(x):return root[(k*x)%4]
        def field(x,j):return times(z(x),u(j+x))
        def Hfull(x,j):
            return sums(times((c(j+x+min(n,0)),0),plus(field(x,j),neg(field(x+n,j)))) for n in (-1,1))
        def Hanch(j):
            return sums(times((c(j+min(n,0)),0),plus(u(j),neg(times(z(n),u(j+n))))) for n in (-1,1))
        for x,j in product(range(4),repeat=2):
            assert Hfull(x,j)==times(z(x),Hanch(j+x));nf+=1

# Independent noncommuting two-component matrix coefficient calculation:
# exponential time-series vs ordered base semigroup and current insertions.
def mx(a,b):
    return tuple(tuple(sum(a[i][j]*b[j][k] for j in range(2)) for k in range(2))for i in range(2))
def add(a,b):return tuple(tuple(x+y for x,y in zip(r,s))for r,s in zip(a,b))
I=((1,0),(0,1));Z=((0,0),(0,0))
def chain(ops):
    out=I
    for op in ops:out=mx(out,op)
    return out
def eval2(x,M,y):return sum(x[i]*M[i][j]*y[j] for i,j in product(range(2),repeat=2))
def comps(n,k):
    if k==0:
        if n==0:yield ()
    else:
        for j in range(n+1):
            for v in comps(n-j,k-1):yield (j,)+v
count=0;multi=0
for data in (1,2,4):
    H=(((3+data,1),(1,2+data)),((1,2),(2,-3)),((0,data),(data,3)),
       ((4,-1),(-1,2)),((data,0),(0,2)))
    assert mx(H[1],H[2])!=mx(H[2],H[1])
    v=((1,-2),(2,data),(0,-1),(-3,1),(data,2))
    power=[I,Z,Z,Z,Z]
    for m in range(8):
        # Direct coefficient of v(z)^* H(z)^m v(z) (-1)^m / m!
        exact=Q((-1)**m,factorial(m))*sum(eval2(v[l],power[4-l-b],v[b])
                                   for l in range(5) for b in range(5-l))
        # Ordered Duhamel; n insertions and base powers a_i. The simplex
        # integral cancels their factorials and leaves the total 1/m!.
        ex=Q(0)
        for l in range(5):
            for b in range(5-l):
                for n in range(min(4-l-b,m)+1):
                    for js in comps(4-l-b,n):
                        if any(j==0 for j in js):continue
                        for aa in comps(m-n,n+1):
                            ops=[]
                            for i in range(n):
                                ops.extend([H[0]]*aa[i]);ops.append(H[js[i]])
                            ops.extend([H[0]]*aa[-1])
                            ex+= Q((-1)**n*(-1)**sum(aa),factorial(m))*eval2(v[l],chain(ops),v[b])
                            multi+=1
        assert ex==exact
        count+=1
        new=[Z]*5
        for l in range(5):
            for j in range(5-l):new[l+j]=add(new[l+j],mx(power[l],H[j]))
        power=new

# Repeated first-current pencil: coefficient of z² in the noncommuting
# signed m-th time derivative of exp(-u(H+zJ)) equals the ordered J,J
# simplex coefficient. Distinct multiplicity and order, no extra factor two.
pencil=0
for seed in (1,3,5):
    H=((3,-seed),(-seed,10));J=((seed,2),(2,1))
    p=[I,Z,Z]
    for m in range(10):
        ordered=Z
        if m>=2:
            for a,b,c0 in comps(m-2,3):
                ordered=add(ordered,chain([H]*a+[J]+[H]*b+[J]+[H]*c0))
        assert ordered==p[2];pencil+=1
        p=[mx(p[0],H),add(mx(p[1],H),mx(p[0],J)),add(mx(p[2],H),mx(p[1],J))]

# Physical exponents (a and beta) on both admissible calendars; retain eta.
# beta=4 log N, R <= C beta² log beta, D <= C(1+log beta)^4,
# M <= C beta^(15/16) in the selected/centered average sense. Logs omitted
# in formal powers of beta only when the reported exponent has strict slack.
checks=0
for eta in (Q(1,300),Q(1,32),Q(1,4)):
    r_beta=-Q(15,96)-eta
    t_beta=2*r_beta-6
    assert 1+8+Q(3,2)*t_beta+Q(15,32)==-3*eta
    assert Q(1,2)+8+Q(3,2)*t_beta <0
    for a_power in [Q(1),Q(1,2)]: # a~N^-a_power
        assert Q(2,3)*a_power-1<0
        checks+=1
for u,x,y,p,q in product([Q(1,3),Q(2),Q(7,2)],[1,2],[-1,3],[2,5],[3,4]):
    assert (x*x/u+u*y*y)*(p*p/u+u*q*q)-(x*q+y*p)**2==(x*p/u-u*y*q)**2
    checks+=1
survive=[(l,b,j) for l,b,j in product(range(1,5),range(1,5),range(2,5)) if l+b+j==4]
assert survive==[(1,1,2)]
print(f'pins={len(pins)} actual_flat_Wilson_Hessian={nw} equivariant_fiber={nf} '
      f'quartic_time_coefficients={count} ordered_Duhamel_words={multi} price_and_balance={checks} '
      f'linear_pencil={pencil} single_vertex_guard={survive}')
