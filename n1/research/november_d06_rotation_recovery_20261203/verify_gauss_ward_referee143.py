"""Independent exact finite checks; examples are not mass-window Wilson estimates."""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
import sympy as s
from itertools import product
dr=Path(__file__).resolve().parent
anchor=dr.parent/'r143_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203'
pins={'good_domain141.md':'bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0','collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96','clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4','shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767','hodge141.md':'eea11f616385cf6e5717621754a39960232c3547','hodge_split141.md':'e2508aa9cb796b5814513d84c1e1ade6c1736f31','hodge_static142.md':'8c3c379bef44cd5e3f5e801d45583a260f5b7e80','hodge_retardation142.md':'daf888b3ba1020593972701fba2d806780c8cb51'}
for fn,h in pins.items():
    p=next(i for i in (dr/fn,anchor/fn) if i.is_file()); b=p.read_bytes()
    value=sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
    assert h==value, (fn,value)
# Real SU(2) rational unit quaternion link fields, no surrogate SO(3) generators.
# Compute the exact derivative of the fundamental plaquette trace w.r.t. U exp(t T_a),
# including the -T_a U^-1 variation at each inverse occurrence. Fourier-sum
# genuine plaquette scalar derivatives on the 4x4 torus for all 16 characters,
# contract the outgoing Ad_U and incoming covectors at each site.
R=s.Rational; Q=lambda a,b,c,d:(a,b,c,d)
one=Q(1,0,0,0); e=[Q(0,1,0,0),Q(0,0,1,0),Q(0,0,0,1)]
def mul(p,q):
    a,b,c,d=p; x,y,z,w=q
    return Q(a*x-b*y-c*z-d*w,a*y+b*x+c*w-d*z,a*z-b*w+c*x+d*y,a*w+b*z-c*y+d*x)
def conj(p): return (p[0],-p[1],-p[2],-p[3])
def neg(p): return tuple(-a for a in p)
def prodq(qs):
    p=one
    for q in qs:p=mul(p,q)
    return p
sites=list(product(range(4),repeat=2))
def shift(x,j,d=1):
    y=list(x); y[j]=(y[j]+d)%4
    return tuple(y)
def rational_unit(m):
    x,y,z=m,1-m,m%3-1
    norm=x*x+y*y+z*z
    return tuple(R(i,1+norm) for i in (1-norm,2*x,2*y,2*z))
links={(x,j):rational_unit(1+(3*x[0]+2*x[1]+5*j)%7) for x in sites for j in range(2)}
assert all(mul(u,conj(u))==one for u in links.values())
# Construct each x-local scalar derivative once. These are concrete tangent
# covector components, not an arbitrarily horizontal hand-chosen vector.
pieces={}
for x in sites:
    path=[((x,0),1),((shift(x,0),1),1),((shift(x,1),0),-1),((x,1),-1)]
    factors=[links[l] if sg>0 else conj(links[l]) for l,sg in path]
    part={}
    for i,(l,sg) in enumerate(path):
        deriv=[]
        for T in e:
            dq=mul(factors[i],T) if sg>0 else neg(mul(T,factors[i]))
            deriv.append(prodq(factors[:i]+[dq]+factors[i+1:])[0])
        part[l]=s.Matrix(deriv)
    pieces[x]=part
adj={l:s.Matrix.hstack(*(s.Matrix(mul(mul(u,T),conj(u))[1:]) for T in e)) for l,u in links.items()}
n_guard=0
for k in sites:
    phase=lambda x:s.I**((k[0]*x[0]+k[1]*x[1])%4)
    w={l:s.zeros(3,1) for l in links}
    for x in sites:
        for l,row in pieces[x].items():w[l]+=phase(x)*row
    wrong=0
    for x in sites:
        div=s.zeros(3,1); naive=s.zeros(3,1)
        for j in range(2):
            l=(x,j); inc=(shift(x,j,-1),j)
            div+=adj[l]*w[l]-w[inc]; naive+=w[l]-w[inc]
        assert all(s.expand(t)==0 for t in div)
        wrong+=any(s.expand(t)!=0 for t in naive)
    assert wrong>0; n_guard+=1
# Nonsymmetric contours: inverse-fibre Ward products are G(z), not G(z)^*.
# Pointwise horizontal kernel need not reduce H. For any input, verify the
# alpha->infinity compressed resolvent, but finite-penalty equality only on
# cyclic horizontal inputs. Gate example has exact rank drop at x=0.
V=s.Matrix([[1,0,0]]); K=s.diag(0,1,1); H=s.Matrix([[2,1,0],[1,3,0],[0,0,4]])
assert H*K!=K*H and H.is_positive_definite
u=s.eye(3)[:,2]
al=s.symbols('al',nonnegative=True)
for z in (s.S(1),2+s.I,-1+s.I):
    G=(H+al*V.H*V+z*s.eye(3)).inv()
    GC=s.diag(0,1/(3+z),1/(4+z))
    assert (G.applyfunc(lambda x:s.limit(x,al,s.oo))-GC).applyfunc(s.simplify)==s.zeros(3)
    assert (G*u-GC*u).applyfunc(s.simplify)==s.zeros(3,1)
    assert ((G.subs(al,0)-GC)*s.eye(3)[:,1]).applyfunc(s.simplify)!=s.zeros(3,1)
x=s.symbols('x',real=True)
B=s.Matrix([[x,0,x*x],[0,x,0]])
q=sum((B[:,[a,b]].det()**2 for a,b in ((0,1),(0,2),(1,2))),s.S(0))
P=s.eye(3)-B.T*(B*B.T).inv()*B
assert s.factor(q)==x**4*(1+x**2)
assert (B*P).applyfunc(s.simplify)==s.zeros(2,3)
assert (P*P-P).applyfunc(s.simplify)==s.zeros(3) and P==P.T
# Exact node reconstruction for both derivatives, leading missed coefficient
# for each parity; demonstrates not assuming an exact off-grid Ward relation.
t=s.symbols('t')
for m in (1,2,3,6):
    nodes=list(range(-m,m+1))
    L=[s.prod((t-v)/s.Integer(u-v) for v in nodes if v!=u) for u in nodes]
    for d in (1,2):
        W=[s.diff(l,t,d).subs(t,0) for l in L]
        for j in range(2*m+1):
            assert sum(c*u**j for c,u in zip(W,nodes))==s.diff(t**j,t,d).subs(t,0)
        bad=t**(d-1)*s.prod(t-u for u in nodes)
        assert all(bad.subs(t,u)==0 for u in nodes) and s.diff(bad,t,d).subs(t,0)!=0
# Both selected powers AFTER the singular-value price, independent calculation.
for eta in (F(1,100),F(3,16)):
    T=-6-F(15,48)-2*eta
    M=F(15,16); B1=2+M/2
    assert F(3,2)*T+4+B1+M/2+F(5,2)==-F(1,32)-3*eta
    assert F(3,2)*T+4+max(4,B1)+M/2+1==-3*eta
print(f'{len(pins)} immutable inputs; 256 true fundamental SU(2) plaquette-gradient stars, {n_guard} wrong undressed-divergence guards; 3 full compressed resolvent limits / cyclic and noncyclic controls; maximal-minor/projection rank-drop fixture; 8 two-sided interpolation/alias checks; both post-projection prices OK')
