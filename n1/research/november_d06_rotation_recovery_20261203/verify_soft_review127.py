"""Independent exact checks; finite diagnostics, not a Wilson ensemble simulation."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from hashlib import sha1

here=Path(__file__).resolve().parent
for name, h in [('soft127.md','8befc7180a636b7208879086355386cc75bf18de'),
                ('Soft127.lean','cd11b7e510a79e78246dcb32fad743b95aed7024'),
                ('verify_soft127.py','a5a4f8fb8a291b05d8911e74524686e9d02d149e')]:
    b=(here/name).read_bytes(); assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h

# Exact signed polynomial coefficients, not value interpolation; both arcs and q=0,1 endpoints.
pc=0
for b in range(1,14):
    for delta in (0,2,4,10):
        N=20*b+8+delta; D=N//2-1
        a={k:(1 if k<2*b else -1) for k in range(b,3*b)}
        v=a | {D-k:-c for k,c in a.items()}
        assert len(v)==4*b and sum(v.values())==0
        forward=Counter(); back=Counter()
        for (d,x),(e,y) in product(v.items(),repeat=2):
            forward[1+d+e]+=x*y; back[N-1-d-e]+=x*y
            assert min(1+d+e,N-1-d-e)>=2*b+1
            assert v[D-d]==-x
        assert forward==back and forward[0]==0 and sum(forward.values())==0
        for q in (Q(1,17),Q(4,5),Q(999,1000)):
            A=sum(c*q**d for d,c in a.items())
            Dq=sum(c*q**d for d,c in v.items())
            assert sum(n*q**k for k,n in forward.items())==q*Dq**2
            assert Dq>=A>0
        pc+=1
def rank(rows):
    piv={}
    for w in rows:
        while w:
            k=w.bit_length()-1
            if k in piv:w ^= piv[k]
            else:piv[k]=w;break
    return len(piv)

def geometry(N,H,u):
    # Periodic 2x2x2 spatial tori; distinct e(x,+i) are retained even on side 2.
    a1=(0-N//2+u)%N; a2=(-u)%N # cut = a+.5
    def in_half(t,mu,a):
        w=2*t+(mu==0)-(2*a+1)
        return min(w%(2*N),(-w)%(2*N))<=2*H
    L=[(t,x,y,z) for t in range(N) for x,y,z in product(range(2),repeat=3)]
    E=[(v,d) for v in L for d in range(4) if in_half(v[0],d,a1) or in_half(v[0],d,a2)]
    ix={e:i for i,e in enumerate(E)}
    def step(v,d):
        a=list(v);a[d]=(a[d]+1)%(N if d==0 else 2);return tuple(a)
    V=set(v for v,d in E) | set(step(v,d) for v,d in E)
    face=[]
    for v,d in E:
        for f in range(d+1,4):
            bd=[(v,d),(step(v,d),f),(step(v,f),d),(v,f)]
            if all(e in ix for e in bd):face.append(sum(1<<ix[e] for e in bd))
    gr=defaultdict(int); woods=[0]*4
    for i,(v,d) in enumerate(E):
        gr[v]^=1<<i;gr[step(v,d)]^=1<<i
        if v[d]==(N if d==0 else 2)-1:woods[d]|=1<<i
    G=list(gr.values())+woods
    rC=len(E)-rank(face); rG=rank(G)
    assert rank(gr.values())==len(V)-2
    assert rC==len(V)-2+6 and rC-rG==3
    for j in range(4):
        # Fundamental full-torus flat cocycle really flat on retained faces.
        assert all((woods[j]&f).bit_count()%2==0 for f in face)
    # σ:t->1-N/2-t; sorted unoriented Z2 cochain after correct re-storage.
    def reflected(e):
        v,d=e;t,x,y,z=v
        return (((1-N//2-t-int(d==0))%N,x,y,z),d)
    for e in E:
        assert reflected(e) in ix and reflected(reflected(e))==e
        assert in_half(e[0][0],e[1],a1)==in_half(reflected(e)[0][0],e[1],a2)
    return len(face),len(E)
gc=0; nf=0
for N,H,u in ((32,1,0),(36,2,0),(36,1,3),(40,2,4),(42,1,0),(52,2,4),(64,3,5)):
    f,e=geometry(N,H,u);gc+=1;nf+=f

# An explicit reflected finite local Gibbs cycle:
# inner X1-a-c-X2 with odd literal source l(a)-l(c);
# outer Y1-t-Y2 and two separate X_i-n_i-Y_i corridors.
# Each site is (adjoint surrogate v, hidden lift bit z), invariant under global z flip.
states=range(6)
v=lambda i:i//2
z=lambda i:i%2
l=lambda i: 1+v(i)**2
def T(i,j):return 2+int(z(i)==z(j))*(1+v(i)+v(j))+int(v(i)==v(j))*3
def kern(X,Y,gate):
    return sum(T(X,n)*T(n,Y) for n in states if not gate or z(X)==z(n)==z(Y))
def A(x1,x2):
    weight=lambda a,c:T(x1,a)*T(a,c)*T(c,x2)
    num=sum(weight(a,c)*(l(a)-l(c)) for a,c in product(states,repeat=2))
    den=sum(weight(a,c) for a,c in product(states,repeat=2))
    return den,Q(num,den)
B=lambda y1,y2:sum(T(y1,n)*T(n,y2) for n in states)
OBS=lambda h:(v(h[0]),v(h[1]),z(h[0])^z(h[1]))
pairs=list(product(states,repeat=2))
counts=0; nc=0; strict=0
for gated in (False,True):
    arr={};Z=0; scores={}
    for X,Y in product(pairs,repeat=2):
        x1,x2=X;y1,y2=Y
        a,f=A(*X);scores[X]=f
        assert A(x2,x1)==(a,-f)
        assert f==A(x1^1,x2^1)[1]
        k=kern(x1,y1,gated)*kern(x2,y2,gated)
        kx=kern(x1,y2,gated)*kern(x2,y1,gated)
        q=a*B(*Y)*k; qx=a*B(*Y)*kx
        arr[X,Y]=(q,qx);Z+=q
        if q and not qx:nc+=1
    for X,Y in arr:
        assert arr[X,Y]==tuple(reversed(arr[X,Y[::-1]]))
        assert arr[X,Y]==arr[X[::-1],Y[::-1]]
    for wx,wy in product(range(2),repeat=2):
        sec=[(X,Y) for X,Y in arr if OBS(X)[2]==wx and OBS(Y)[2]==wy and sum(arr[X,Y])>0]
        if not sec:continue
        den=sum(arr[t][0] for t in sec);assert den>0
        s2=Q(0);fund=Q(0);red=Q(0)
        yg=defaultdict(int);yn=defaultdict(Q)
        data=defaultdict(lambda:[0,0]);fm={}
        for X,Y in sec:
            q,qx=arr[X,Y]; m=Q(q+qx,2)
            b=Q(q-qx,q+qx)
            f=scores[X];s2+=q*f*f; fund+=m*f*f*(1-b*b)
            assert (1-b*b)==Q(4*q*qx,(q+qx)**2)
            yg[OBS(Y)]+=q;yn[OBS(Y)]+=q*f
            a=OBS(X),OBS(Y);data[a][0]+=q;data[a][1]+=qx
            if a in fm: assert fm[a]==f 
            fm[a]=f; counts+=1
        ep=sum(s0**2/yg[y] for y,s0 in yn.items() if yg[y])
        for a,(q,qx) in data.items():
            bread=Q(q-qx,q+qx)
            red+=Q(q+qx,2)*fm[a]**2*(1-bread*bread)
        assert sum(yn.values())==0
        assert 0<=fund<=red<=s2-ep
        strict+=int(fund<red)
assert nc>0 and strict>0
print(f'PASS {pc} complete exact two-arc coefficient identities (endpoints and physical-band sign); {gc} actual periodic two-whisker four-dimensional collar cohomology/restriction/reflection checks ({nf} faces); {counts} straight/crossed gated/ungated microscopic Gibbs scores, {nc} forbidden-cross guards, {strict} strict reduced-adjoint-overlap improvements.')
