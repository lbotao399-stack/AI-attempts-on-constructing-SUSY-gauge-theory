"""Packed fixed-site LU magnitude reference. Do not authorize large factor runs here."""
from dataclasses import dataclass
from fractions import Fraction as F
from collections import deque
import hashlib,json,numpy as np

@dataclass
class Plan:
    size: int
    order: tuple
    graph: tuple
    front: tuple
    slots: tuple
    values_bytes: int
    max_front: int
    hash: str

def bits(a):
    while a:
        j=(a&-a).bit_length()-1;yield j;a^=1<<j

def plan(graph,order):
    n=len(graph); order=tuple(int(i) for i in order)
    if tuple(sorted(order))!=tuple(range(n)):raise ValueError('permutation')
    g=list(map(int,graph)); mask=(1<<n)-1
    if any(z<0 or z&~mask or z>>i&1 or any(not (g[j]>>i&1) for j in bits(z)) for i,z in enumerate(g)):
        raise ValueError('invalid symmetric site graph')
    at=[0]*n
    for i,j in enumerate(order):at[j]=i
    G=tuple(sum(1<<at[k] for k in bits(g[j])) for j in order)
    h=list(G);fs=[];slots=[{i} for i in range(n)]
    for k in range(n):
        vv=tuple(j for j in bits(h[k]) if j>k)
        fs.append(vv)
        for i in vv:
            slots[k].add(i);slots[i].add(k)
            for j in vv:
                if j!=i:h[i]|=1<<j
    slots=tuple(tuple(sorted(row)) for row in slots)
    md=dict(n=n,order=order,front=fs,slots=slots)
    sh=hashlib.sha256(json.dumps(md,separators=(',',':')).encode()).hexdigest()
    return Plan(n,order,g,tuple(fs),slots,2304*sum(map(len,slots)),1+max(map(len,fs),default=0),sh)

def q(x):return (F(float(x.real)),F(float(x.imag)))
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def cj(x):return x[0],-x[1]
def mul(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def zsum(seq):
    p=(F(0),F(0))
    for v in seq:p=add(p,v)
    return p
def ab(x):return abs(x[0])+abs(x[1])
def pivot_gate(P,min_floor):
    # H reconstructed EXACTLY from stored complex128 pivot; Cholesky is only a test-vector generator.
    n=len(P);PQ=[[q(z) for z in row] for row in P]
    H=[[tuple(z/2 for z in add(PQ[i][j],cj(PQ[j][i]))) for j in range(n)] for i in range(n)]
    Hf=np.array([[complex(float(a),float(b)) for a,b in row] for row in H])
    X=np.linalg.solve(np.linalg.cholesky(Hf),np.eye(n))
    if not np.isfinite(X).all():raise ArithmeticError('nonfinite pivot preconditioner')
    XQ=[[q(z) for z in row] for row in X]
    LH=[[zsum(mul(XQ[i][k],H[k][j]) for k in range(n)) for j in range(n)] for i in range(n)]
    err=max(sum(ab(add(zsum(mul(LH[i][k],cj(XQ[j][k])) for k in range(n)),(-int(i==j),0))) for j in range(n)) for i in range(n))
    if err>=1:raise ArithmeticError('pivot congruence not certified')
    ival=(1-err)/(max(sum(map(ab,r)) for r in XQ)*max(sum(ab(XQ[i][j]) for i in range(n)) for j in range(n)))
    if ival<=F(min_floor):raise ArithmeticError('pivot accretivity below strict floor')
    return float(ival),float(err)

def factor(mplan,blocks,*,positive_orientation_attestation,max_sites=32,head_tail=2,min_floor=1e-10,solve_tol=1e-12):
    # Strict permission/cost guard BEFORE packed value allocation.
    n=mplan.size
    if n>max_sites:raise PermissionError('site count exceeds explicit factor cap, plan only')
    if not isinstance(head_tail,int) or not 0<=head_tail<=8:raise ValueError('head/tail cap')
    if positive_orientation_attestation is not True:raise ValueError('positive Pf orientation unverified')
    graph=mplan.graph
    need={(i,i) for i in range(n)}|{(i,j) for i,z in enumerate(graph) for j in bits(z)}
    if set(blocks)!=need:raise ValueError('initial structural blocks incomplete or unknown')
    for a in blocks.values():
        if a.shape!=(12,12) or a.dtype!=np.complex128 or not np.isfinite(a).all():
            raise ValueError('bad 12x12 block')
    m=0;ix=[]
    for row in mplan.slots:
        ix.append({j:m+k for k,j in enumerate(row)});m+=len(row)
    data=np.zeros((m,12,12),complex)
    assert data.nbytes==mplan.values_bytes
    at={j:i for i,j in enumerate(mplan.order)}
    for (i,j),v in blocks.items():data[ix[at[i]][at[j]]]=v
    head=[];tail=deque(maxlen=head_tail);digest=hashlib.sha256();phase=1.+0j;lg=0.
    for k,nb in enumerate(mplan.front):
        P=data[ix[k][k]]
        lb,e=pivot_gate(P,min_floor)
        ps,val=np.linalg.slogdet(P)
        if not np.isfinite(val) or not np.isfinite(ps) or abs(ps)<.5:raise ArithmeticError('singular pivot determinant')
        phase*=ps;lg+=val
        ratio=0.
        for j in nb:
            a=data[ix[k][j]]
            y=np.linalg.solve(P,a)
            nom=float(np.max(abs(P@y-a)))
            den=1+float(np.linalg.norm(P,np.inf)*np.linalg.norm(y,np.inf)+np.linalg.norm(a,np.inf))
            if not np.isfinite([nom,den]).all():raise ArithmeticError('nonfinite solve residual')
            r=nom/den
            if r>solve_tol or not np.isfinite(y).all():raise ArithmeticError('block solve residual or nonfinite beyond threshold')
            ratio=max(ratio,r)
            for i in nb:
                w=data[ix[i][j]]
                w-=data[ix[i][k]]@y
                if not np.isfinite(w).all():raise ArithmeticError('nonfinite Schur update')
        v=dict(pivot=k,source_site=mplan.order[k],nbr=len(nb),accretivity_stored_lower=lb,congruence_error_upper=e,max_scaled_solve_residual=ratio)
        d=json.dumps(v,sort_keys=True,allow_nan=False).encode()
        digest.update(len(d).to_bytes(8,'big')+d)
        if k<head_tail:head.append(v)
        tail.append(v)
    if abs(phase-1)>1e-8:raise ArithmeticError('det phase disagrees with positive orientation')
    return dict(status='PASS',plan=mplan.hash,half_logdet=float(lg/2),site_pivots=n,pivot_receipt_head=head,
                pivot_receipt_tail=list(tail),all_pivot_events_sha256=digest.hexdigest(),storage_bytes=data.nbytes,
                stored_pivot_certified=True,global_logdet_outward_certified=False)
