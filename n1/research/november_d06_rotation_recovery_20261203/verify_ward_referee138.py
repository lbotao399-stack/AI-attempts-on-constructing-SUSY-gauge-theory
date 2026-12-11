"""Independent finite algebra checks of Ward R138; no Wilson continuum simulation."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from hashlib import sha1
from math import prod

here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
pins={'electric_candidate115.md':'7fdc2384262321fa4505acdc919eee24a08baf0c',
      'physical_tangent135.md':'5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
      'flip117.md':'2f262908c32852321d5754cd941755124641bc73',
      'haar_ball_wilson_graphs.md':'be4e1b97b58210697fd03a5f1034b26dd486e17d',
      'instantaneous_window137.md':'16cf5d7f282cb7628dad59de43e33822b77a3940'}
for n,h in pins.items():
    g=[here/n,here.parent/'r137_leads'/'replay_repo'/scope/n]
    assert any((b:=p.read_bytes()) and sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()==h for p in g if p.is_file())
def qm(u,v):
    a,b,c,d=u;e,f,g,h=v
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def qc(q):return (q[0],-q[1],-q[2],-q[3])
def dot(a,b):return sum((x*y for x,y in zip(a,b)),Q())
one=(1,0,0,0); a=(Q(3,5),Q(4,5),0,0); b=(Q(5,13),0,0,Q(12,13))
keys=[one,a,b,qm(a,b),qm(b,a),qc(a),qc(b)]
def word(*args):
    p=one
    for q in args:p=qm(p,q)
    return p
rect=0
for u,v,l,r in product(keys,repeat=4):
    # Top and bottom spatial link in two endpoint frames, independent vertical
    # frame transports. In a fixed common convention their scalar is one
    # rectangle, with the opposite temporal orientation at its two sides.
    assert dot(u,word(l,v,qc(r)))==word(qc(u),l,v,qc(r))[0]
    assert dot(word(a,u,qc(b)),word(a,l,v,qc(r),qc(b)))==dot(u,word(l,v,qc(r)))
    rect+=1
def eye(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def tr(a):return list(map(list,zip(*a)))
def mm(a,b):return [[dot(r,c) for c in tr(b)] for r in a]
def plus(a,b):return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def sc(c,a):return [[c*x for x in row] for row in a]
def zero(n):return [[Q(0)]*n for _ in range(n)]
def matsum(ms,n):
    z=zero(n)
    for m in ms:z=plus(z,m)
    return z
def bd(A,B):
    n=len(A);m=len(B)
    return [row+[Q()]*m for row in A]+[[Q()]*n+row for row in B]
def diag(x):return [[u*int(i==j) for j in range(len(x))] for i,u in enumerate(x)]
def kro(a,b):return [[x*y for x in r for y in t] for r in a for t in b]
def sandwich(A,B):return mm(tr(A),mm(B,A))
K=kro([[Q(5),Q(4)],[Q(4),Q(5)]],eye(2));k=kro([[Q(2),Q(1)],[Q(1),Q(2)]],eye(2));assert mm(k,k)==K
U=[one,a]; M=[kro(diag([u[t] for u in U]),eye(2)) for t in range(4)]
assert matsum((mm(m,m) for m in M),4)==eye(4)
Kb=kro([[K[2*i][2*j]*dot(U[i],U[j]) for j in range(2)]for i in range(2)],eye(2))
assert Kb==matsum((sandwich(m,K) for m in M),4)
c=kro(eye(2),[[Q(0),Q(1)],[Q(0),Q(0)]]); cs=[c,tr(c)]
transfer=0
for v in range(1,8):
    J=bd([[Q(1),Q(v)],[Q(0),Q(2)]],[[Q(2),Q(-1)],[Q(1),Q(v+1)]])
    C=mm(J,tr(J)); Y=mm(tr(J),k); T=mm(Y,tr(Y)); X=mm(tr(Y),Y)
    assert sandwich(J,Kb)==matsum((sandwich(m,T) for m in M),4)
    assert mm(k,mm(matsum((mm(d,mm(C,tr(d))) for d in cs),4),k))==matsum((mm(d,mm(X,tr(d))) for d in cs),4)
    transfer+=2
# Rational orthonormal column isometry and positive diagonal transfer; check
# subtracting the mean, leakage and no-volume thermal Bessel, not a model.
variance=deep=0
for n in range(4,9):
    for m in range(2,n):
        z=[Q(i+1) for i in range(n)]; den=dot(z,z); I=eye(n)
        R=plus(I,[[-2*x*y/den for x in z] for y in z])
        assert mm(tr(R),R)==I
        vs=tr(R)[:m]
        ext=[Q(1,2**j) for j in range(m)]
        eig=[Q(1,3**j) for j in range(n)]
        for i,u in enumerate(vs):
            q=[v/ext[i] for v in eig]
            mu=sum(a*a*t for a,t in zip(u,q))
            v=[t*a for t,a in zip(q,u)]
            coeff=[dot(w,v) for w in vs]
            vv=sum(a*a*(t-mu)**2 for a,t in zip(u,q))
            rem=[v[t]-sum(co*w[t] for co,w in zip(coeff,vs)) for t in range(n)]
            assert vv==sum(c*c for j,c in enumerate(coeff) if j!=i)+dot(rem,rem)
            assert vv==sum(u[k]**2*u[l]**2*(q[k]-q[l])**2 for k in range(n) for l in range(n))/2
            variance+=1
            for eps in [Q(1,64),Q(1,8),Q(1,3),Q(2,3)]:
                # Deep union measured on actual i output, not independent masses.
                w=[t*a*(t<eps) for t,a in zip(q,u)]
                total=Q()
                for j in range(i+1,m):
                    ov=sum(vs[j][k]*u[k]*q[k]*(q[k]<eps or eig[k]/ext[j]<eps) for k in range(n))
                    assert ov==dot(vs[j],w)
                    total+=ov**2
                assert total<=eps**2
                assert total<=eps**3*sum(a*a/t for a,t in zip(u,q))
                deep+=1
# Independent local Clifford-grade check: use a full 16-coordinate CAR algebra
# including off-anchor fields; implement ordered monomial signs directly.
def signmul(a,b):
    return -1 if sum(((a>>(k+1)).bit_count()) for k in range(16) if b>>k&1)%2 else 1
grades=0
for w in range(65536):
    if w.bit_count()%2:continue
    s=sum(signmul(1<<k,w)*signmul((1<<k)^w,1<<k) for k in range(12))
    assert Q(s,2)-6==-(w&4095).bit_count()
    grades+=1
print(f'PASS: {len(pins)} immutable inputs; {rect} two-frame quaternion rectangle/gauge tests; {transfer} noncommuting site vs midpoint embeddings; {variance} isometric spread/leakage; {deep} nested Bessel bounds; {grades} even Clifford words including external coordinates.')
