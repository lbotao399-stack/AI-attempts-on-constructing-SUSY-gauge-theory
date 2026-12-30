"""Exact rational finite Fourier regression on the existing hard2 tree/solved/free fixture.
Only the flat bare quadratic H=D_R^*D_R; not full prepared/interacting mark."""
import itertools
import sympy as s
roots=list(itertools.product(range(2),repeat=4))
edges=list(itertools.product(roots,range(4))); Eidx={e:k for k,e in enumerate(edges)}
pairs=list(itertools.combinations(range(4),2)); faces=list(itertools.product(roots,pairs)); Fidx={f:k for k,f in enumerate(faces)}
zero=(0,)*4
def unit(i):return tuple(int(j==i) for j in range(4))
def addbit(r,i):
    rr=list(r); cr=rr[i];rr[i]=1-rr[i];return tuple(rr),cr
tr=[]
for child in roots[1:]:
    i=max(j for j in range(4) if child[j]); parent=list(child);parent[i]=0
    tr.append(Eidx[(tuple(parent),i)])
sol=[Eidx[(unit(i),i)] for i in range(4)]
free=[k for k in range(64) if k not in tr+sol]
assert len(free)==45
ix={k:i for i,k in enumerate(free)}
# actual ordered transported fine tiles, linearized transports are identity at flat.
tiles=[Fidx[(r,(0,1))] for r in [(1,0,0,0),zero,(1,1,0,0),(0,1,0,0)]]
def d_free(p): # p in {0,pi}^4 encoded bits
    D=s.zeros(96,45)
    def add(k,e,c):
        j=Eidx[e]
        if j in ix: D[k,ix[j]]+=c
    for k,(r,(i,j)) in enumerate(faces):
        ri,ci=addbit(r,i);rj,cj=addbit(r,j)
        add(k,(r,j),-1);add(k,(ri,j),(-1)**(p[i]*ci))
        add(k,(r,i),1);add(k,(rj,i),-(-1)**(p[j]*cj))
    return D
cov=s.zeros(4)
for p in itertools.product(range(2),repeat=4):
    D=d_free(p)
    H=D.T*D
    E=D.extract(tiles,list(range(45)))
    assert s.ones(1,4)*E==s.zeros(1,45)
    C=E*H.inv(method='DM')*E.T
    assert C*s.ones(4,1)==s.zeros(4,1)
    assert C==C.T
    cov+=C/16
assert cov*s.ones(4,1)==s.zeros(4,1)
coef=-s.Rational(1,2)*sum(3*cov[j,j]+2*cov[i,j] for i in range(4) for j in range(4) if i!=j)
coef+=sum(-3*cov[j,k]+cov[i,k]-3*cov[i,j] for i,j,k in itertools.combinations(range(4),3))
assert s.simplify(coef-(-s.Rational(7,2)*s.trace(cov)+sum(-3*cov[j,k]+cov[i,k]-3*cov[i,j] for i,j,k in itertools.combinations(range(4),3))))==0
print('PASS 16 exact hard-two flat constrained Fourier modes, genuine covariance sum-zero')
print('C=',cov)
print('intrinsic cubic coefficient =',coef,'=',s.N(coef,12))
