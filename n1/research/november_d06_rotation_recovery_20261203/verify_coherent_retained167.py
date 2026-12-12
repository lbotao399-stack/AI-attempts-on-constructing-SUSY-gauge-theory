"""R167 exact finite coloring, quaternion coherence and rational gap margins."""
from fractions import Fraction as Q
from itertools import product

D = range(4)
MUL = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
n_case = n_masks = 0
for N in (None, 4, 6, 8, 10):
    def step(x,j,d=1):
        return tuple(((v+(d if i==j else 0))%N if N else v+(d if i==j else 0)) for i,v in enumerate(x))
    def col(e):
        x,i=e
        p=tuple(v%2 for v in x)
        t=0
        for j in D:
            if p[j]: t^=j
        return t^MUL[2^(sum(p)%2)][i]
    def faces(e):
        x,i=e
        for j in D:
            if j==i: continue
            for b in (x,step(x,j,-1)):
                u,v=sorted((i,j))
                yield frozenset(((b,u),(step(b,u),v),(step(b,v),u),(b,v)))
    for p,i in product(product((0,1),repeat=4),D):
        e=(p,i)
        EF=list(faces(e))
        assert len(set(EF))==6
        for c in D:
            if c==col(e): continue
            by_face=[]
            for F in EF:
                assert sorted(map(col,F))==list(D)
                by_face.append(next(a for a in F if col(a)==c))
            assert len(set(by_face))==6
            n_case+=1
            for trimmed in product((0,1),repeat=6):
                selected=[a for a,k in zip(by_face,trimmed) if k]
                stencil=set(F for F,k in zip(EF,trimmed) if not k)
                for a in selected:
                    prev=set(faces(a))
                    assert len(prev)==6 and sum(e in F for F in prev)==1
                    stencil|=prev
                assert len(stencil)<=6*len(selected)+6-len(selected)<=36
                n_masks+=1

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(c,a): return tuple(c*x for x in a)
def conj(a): return tuple(a[0] if i==0 else -a[i] for i in D)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def invnorm(a): return dot(a,a)
def mult(a,b):
    w,x,y,z=a; p,u,v,t=b
    return (w*p-x*u-y*v-z*t,w*u+x*p+y*t-z*v,w*v-x*t+y*p+z*u,w*t+x*v-y*u+z*p)
def stereo(t):
    s=sum(x*x for x in t)
    return ((1-s)/(1+s),)+tuple(2*x/(1+s) for x in t)

delta=Q(1,100)
q_roster=[
    stereo(tuple(Q(t,5) for t in pos)) for ii,pos in enumerate(product((-1,0,1),repeat=3)) if ii%3==0]
qt=0
for b,l,r,fl in product(q_roster,q_roster,q_roster,(False,True)):
    def forward(x):
        return mult(mult(l,conj(x) if fl else x),r)
    def backward(x):
        x=mult(mult(conj(l),x),conj(r))
        return conj(x) if fl else x
    uj=forward(b)
    s=(Q(0),)*4
    for j in range(5):
        v=mult(uj,stereo((Q(j-2,1000),Q(1,1000),Q(-2,1000))))
        assert invnorm(v)==1 and invnorm(sub(v,uj))<=delta**2
        s=add(s,v)
    A=backward(s)
    assert backward(uj)==b and invnorm(A)==invnorm(s)
    assert invnorm(sub(A,scale(5,b)))<=100*delta**2
    assert invnorm(add(A,b))==invnorm(A)+1+2*dot(A,b)
    qt+=1

assert ((Q(6,25)+Q(3,8))*10)**2<39
assert 39<((Q(1,2)-Q(1,32))*40/3)**2
for x in (Q(6,25),Q(1)):
    assert Q(15,2)*x-1-5*x*x>=Q(1,2)
assert Q(6)*Q(2,3)*Q(6,25)-Q(1,100)>Q(1,2)
assert Q(6)*Q(2,3)*Q(5,36)*Q(1,2)-Q(3,100)>Q(1,5)
assert Q(6)*Q(2,3)*Q(1,32)-Q(1,100)>Q(1,10)
assert 4*(Q(15,16)*Q(45,8))-4 == Q(547,32)
assert 60*Q(3,20)==9 and 2*Q(9,50)==Q(3,5)**2
assert 4*Q(15,16)*Q(3,20)==Q(9,16)
assert 4*Q(15,16)*Q(9,50)==Q(27,40)
assert Q(9,32)>Q(1,5)
print(f"R167 coherent retained link: {n_case} first-color star rosters, {n_masks} trimmed stencils, {qt} oriented rational quaternion cone fixtures, exact margins PASS")
