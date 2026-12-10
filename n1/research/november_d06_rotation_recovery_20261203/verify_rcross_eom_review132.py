"""Independent Rcross Berezin-EOM coefficient check on true AP noncommuting geometry."""
from pathlib import Path
from itertools import product
from random import Random
import hashlib,sympy as S
here=Path(__file__).resolve().parent
pins={
'ward_link_eom129.md':('r129_research','3aa553bd9eeb47eeb166b3c7ba95a1879f79b658'),
'ward_vertex128.md':('r128_research','6c1b1f213dc0521c8c80204fb595b68927b40798'),
'reverse117.md':('r117_research','a48f29d6d76e4d931a4ffdf4d8e7053cc01b362a'),
'ward127.md':('r127_research','b2632951aa62365ef79267b0f9095ae3464ac8be')}
for name,(folder,h) in pins.items():
    p=next(p for p in (here/name,here.parent/folder/name) if p.is_file())
    b=p.read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
R=S.Rational;I=S.I;rng=Random(132720)
eps=S.Matrix([[0,1],[-1,0]]);z=S.zeros(2)
g0=S.diag(1,1,-1,-1)
pauli=[S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
gs=[S.BlockMatrix([[z,I*p],[-I*p,z]]).as_explicit() for p in pauli]
C4=S.BlockMatrix([[z,eps],[eps,z]]).as_explicit()
kr=lambda a,b:S.kronecker_product(S.SparseMatrix(a),S.SparseMatrix(b))
def equal(a,b):return all(S.expand(v)==0 for v in S.SparseMatrix(a-b).todok().values())
def adj(q):
    w,x,y,z=q
    return S.Matrix([[w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)],
       [2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)],
       [2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z]])
pool=[(1,0,0,0),(R(1,2),)*4,(R(3,5),R(4,5),0,0),(R(3,5),0,R(-4,5),0),(R(3,5),0,0,R(4,5))]
n=4;sites=list(product(range(n),repeat=2));ix={p:k for k,p in enumerate(sites)};d=3*len(sites)
def at(p,a,s=1):return tuple((v+s)%n if j==a else v for j,v in enumerate(p))
def shift(a):
    rr={}
    for p in sites:
        q=at(p,a);sign=-1 if p[a]==n-1 else 1;A=adj(rng.choice(pool))*sign
        for c,j in product(range(3),repeat=2):
            if A[c,j]:rr[3*ix[p]+c,3*ix[q]+j]=A[c,j]
    return S.SparseMatrix(d,d,rr)
Id=S.eye(4*d);C=kr(C4,S.eye(d));sharp=lambda Q:-C*Q.T*C
comm=lambda A,B:A*B-B*A
anti=lambda A,B:A*B+B*A
checks=0;contacts=0
for gsx in gs:
    T=[shift(0),shift(1)]
    ts=[kr(S.eye(4),t) for t in T]
    g=[kr(g0,S.eye(d)),kr(gsx,S.eye(d))]
    pm=[(Id-q)/2 for q in g];pp=[(Id+q)/2 for q in g]
    H=[pm[a]*ts[a]+pp[a]*ts[a].T for a in range(2)]
    Div=(ts[0]-ts[0].T)/2
    D=(4-R(1,47))*Id-H[0]-H[1]
    assert equal(comm(Div,H[0]),S.zeros(4*d));checks+=1
    assert equal(comm(Div,H[1]),-comm(Div,D));checks+=1
    for _ in range(3):
        weights={p:rng.randrange(-3,4) for p in sites}
        phi=kr(S.eye(4),S.diag(*[weights[p] for p in sites for c in range(3)]))
        G=anti(phi,Div)/2
        assert equal(sharp(G),-G) and S.trace(G)==0;checks+=2
        lhs=anti(phi,comm(Div,H[1]))/2
        rhs=-comm(G,D)+anti(Div,comm(phi,D))/2
        assert equal(lhs,rhs);checks+=1
        Bs=[]
        for a in range(2):
            # periodic scalar profile difference; AP sign only in actual fermion shift.
            h={p:weights[at(p,a)]-weights[p] for p in sites}
            m=kr(S.eye(4),S.diag(*[h[p] for p in sites for c in range(3)]))
            Bs.append(-pm[a]*m*ts[a]+pp[a]*ts[a].T*m)
            independent=ts[a]*phi-phi*ts[a]
            assert equal(independent,m*ts[a]);checks+=1
            assert equal(sharp(Bs[-1]),-Bs[-1]);checks+=1
        assert equal(comm(phi,D),-Bs[0]-Bs[1]);checks+=1
        assert equal(lhs,-comm(G,D)-sum((anti(Div,B)/2 for B in Bs),S.zeros(4*d)));checks+=1
        # EOM contact on finite arbitrary Grassmann bilinear Q(J):
        # field variation inserts G^sharp J + J G.
        J=Id+H[0]+H[1]
        assert equal(sharp(J),J)
        dmark=sharp(G)*J+J*G
        assert equal(dmark,comm(J,G));contacts+=1
# Independent exact finite scalar summation by parts, both time/spatial nonconstant weights.
tel=0
for a in range(2):
    for _ in range(16):
        phi={p:R(rng.randrange(-6,7),3) for p in sites}
        K={p:R(rng.randrange(-5,6),7) for p in sites}
        assert -sum((phi[at(p,a)]-phi[p])*K[p] for p in sites)==sum(phi[p]*(K[p]-K[at(p,a,-1)]) for p in sites)
        tel+=1
print(f'PASS {len(pins)} pins; {checks} actual signed adjoint Wilson coefficient/charge/trace EOM guards; {contacts} bilinear spectator coefficient checks; {tel} profile telescopes')
