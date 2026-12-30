"""Independent exact checks for MeasureReview.md sections 3 and 4.
OpenAI Codex /root/flat, issue #1655. Run python3 -I -B reviewer.py.

The quaternion witness uses theta = pi/2. Signed integers 1, 2, 3, 4 encode
the scalar unit and the three -i sigma_j. The checked v is 2g Y in increasing
plane orientation. The face signs vary independently in each trial plane.
These group elements witness nonzero polynomials, with no admissibility claim.

The gamma matrices use the four chiral upper-right blocks -i sigma_j and I.
Check their reflection law and the two ordered spin pairings exactly.
"""
if not __debug__:
    raise RuntimeError("Run without -O")

from itertools import combinations, product
planes = tuple((i,j) for i,j in combinations(range(1,5),2))
def sign(a): return -1 if a<0 else 1
def mul(a,b):
    x,y=abs(a),abs(b)
    v=sign(a)*sign(b)
    if x==1 or y==1: return a*b
    if x==y: return -v
    return v*(9-x-y)*(1 if (x,y) in {(2,3),(3,4),(4,2)} else -1)
def inv(a): return a if abs(a)==1 else -a
def step(x,i):
    return tuple((v+sign(i)*(j==abs(i)))%N for j,v in enumerate(x,1))
def run(U,i,j):
    w=(i,j,-i,-j)
    for h in range(4):
        q=1
        pos=O
        base=O
        for l,t in enumerate(w[h:]+w[:h]):
            new=step(pos,t)
            if t<0 and l<2: base=step(base,t)
            a=U.get((new if t<0 else pos,abs(t)),1)
            q=mul(q,inv(a) if t<0 else a)
            pos=new
        assert pos==O
        yield (base,tuple(sorted((i,j)))),q
def rec(axis,ts):
    U={}
    for i,d in enumerate(other):
        U[(step(O,axis),d)]=i+2
        U[(step(O,d),axis)]=ts[i]
    assert len(U)==6
    return {ij:list(run(U,*ij)) for ij in planes}
for N in [2,4]:
    O=(N-1,0,N-1,0)
    tests=0
    for axis in range(1,5):
        other=tuple(d for d in range(1,5) if d!=axis)
        cache={s:rec(axis,s) for s in product([-1,1], repeat=3)}
        trial=[tuple(sorted((axis,d))) for d in other]
        bases=[(x,trial[i]) for i,d in enumerate(other) for x in
            [O,step(O,-axis),step(step(O,-axis),-d),step(O,-d)]]
        assert len(set(bases))==12
        for bits in product([-1,1], repeat=12):
            z=dict(zip(bases,bits))
            s=tuple(-bits[i]*bits[i+1] if N==2 else 1 for i in range(0,12,4))
            for ij,leaves in cache[s].items():
                v=[0,0,0]
                for k,q in leaves:
                    if abs(q)!=1: v[abs(q)-2]+=sign(q)*z[k]
                if ij in trial:
                    i=trial.index(ij)
                    orient=1 if axis==ij[0] else -1
                    m=-2*bits[4*i+1] if N==2 else bits[4*i]
                    assert v==[int(i==j)*orient*m for j in range(3)]
                else:
                    assert all(abs(q)==1 for k,q in leaves)
                tests+=1
    print('side',N,'independent quaternion tests',tests)

import sympy as s
from itertools import combinations
I=s.I; E=s.eye(2); z=s.zeros(2)
A=[s.Matrix([[0,-I],[-I,0]]),s.Matrix([[0,-1],[1,0]]),s.diag(-I,I),E]
gs=[s.BlockMatrix([[z,a],[a.H,z]]).as_explicit() for a in A]
G=s.diag(1,1,-1,-1)
assert gs[0]*gs[1]*gs[2]*gs[3]==G
J=s.Matrix([[0,1],[-1,0]]); C=-s.diag(J,J)*G
assert C==-C.inv()
assert s.eye(4)[:2,:]*(-C)*(J*s.eye(4)[:2,:]).T==E
normals=[s.eye(4)[:,i] for i in range(4)]
normals+=[(normals[i]-normals[j])/s.sqrt(2) for i,j in combinations(range(4),2)]
def equal(x,y):
    assert s.simplify(x-y)==s.zeros(4),(n,s.simplify(x-y))
for n in normals:
    R=s.eye(4)-2*n*n.T
    Q=G*sum((n[i]*gs[i] for i in range(4)),s.zeros(4))
    equal(Q*Q.H,s.eye(4))
    equal(Q*G*Q.H,-G)
    for i,g in enumerate(gs):
        equal(Q*g*Q.H,sum((R[j,i]*gs[j] for j in range(4)),s.zeros(4)))
print('all ten reflection generators and two spin pairings passed')
