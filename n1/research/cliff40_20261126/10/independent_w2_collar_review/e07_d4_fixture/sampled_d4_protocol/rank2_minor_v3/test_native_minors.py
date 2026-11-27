import itertools,json,math,sys
from pathlib import Path
import numpy as np
from scipy.linalg import solve,svdvals,eigvals
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent/'patched'))
import ward_sample as w
from wilson_gauge import initial,geometry
from e07_minors import rank2, complete_pivots, pf, selected

def nat(seed,n=2):
    g=geometry(n); N=12*len(g[0]); u=initial(n,np.random.default_rng(seed),True)
    walk,rot=w.shifts(u,g)
    d=w.hop(np.eye(N,dtype=complex).reshape(-1,4,3,N),walk,rot).reshape(N,N)
    c=w.GAMMA[0]@w.GAMMA[2]
    assert np.array_equal(c.T,-c)
    assert all(np.array_equal(g.T@c,-c@g) for g in w.GAMMA)
    C=np.kron(np.eye(len(g[0])),np.kron(c,np.eye(3)))
    def m(q):
        D=d+q*np.eye(N); A=np.einsum('ab,bc->ac',C,D)
        np.testing.assert_allclose(A.T,-A,atol=4e-15,rtol=0)
        return (A-A.T)/2,D
    return d,C,m
def exact_test():
    from fractions import Fraction as F
    # Signed-integer pf by matchings, independent of floating elimination.
    def slow(a):
        return 1 if not len(a) else sum((-1)**(j+1)*a[0][j]*slow([[a[k][l] for l in range(len(a)) if l not in (0,j)] for k in range(len(a)) if k not in (0,j)]) for j in range(1,len(a)))
    A=np.zeros((6,6),dtype=int); A[0,1]=2; A[2,3]=-4; A-=A.T
    R=np.array([[1,0,2,0,0,1],[0,1,0,-1,0,0],[0,0,1,0,3,0],[0,0,0,1,1,2],[0,0,0,0,1,-1],[0,0,0,0,0,1]])
    A=R@A@R.T
    assert slow(A.tolist())==0
    checked=0
    for order in (complete_pivots(A,2)[0],list(reversed(complete_pivots(A,2)[0]))):
        try: rr=rank2(A,order)
        except np.linalg.LinAlgError: continue
        assert abs(rr[3])<1e-15
        checked+=1
        for i,j in itertools.combinations(range(6),2):
            ids=[k for k in range(6) if k not in (i,j)]
            ex=(-1)**(i+j+1)*slow(A[np.ix_(ids,ids)].tolist())
            c=selected(rr,[i],exact_rank2=True)[j,0]
            assert abs(ex-c)<1e-12,(i,j,ex,c)
    assert checked>=1
    return 15*checked

def main():
    d,C,m=nat(173)
    # Reference runs on the trivial quaternion field, not an arbitrary sqrt(det).
    # Dfree is from the exact same AP geometry and hop coefficients.
    g=geometry(2); N=len(C); U=np.zeros((len(g[0]),4,4)); U[:,:,0]=1
    ws,rs=w.shifts(U,g)
    d0=w.hop(np.eye(N,dtype=complex).reshape(-1,4,3,N),ws,rs).reshape(N,N)
    ref=pf(np.einsum('ab,bc->ac',C,d0+4*np.eye(N)))
    assert abs(ref.imag)<1e-10*abs(ref)
    phase=np.conjugate(ref/abs(ref)); assert abs(ref)>0
    ev=eigvals(d); q=float(max(e.real for e in ev if abs(e.imag)<1e-10))
    q0=q # from negative real eigen pair below, NOT an exact interval root
    near=min(ev,key=lambda x:abs(x+q))
    assert abs(near+q)<1e-10
    A,D=m(q); sig=svdvals(A); assert sig[-2]<1e-13 and sig[-3]>1e-4
    order=complete_pivots(A,2)[0]; rr=rank2(A,order)
    tol=1e-8
    # Compare a stable chosen cofactor to an independently factored principal minor.
    i,j=sorted(order[-2:]); keep=[k for k in range(N) if k not in (i,j)]
    direct=(-1)**(i+j+1)*pf(A[np.ix_(keep,keep)])
    cb=selected(rr,[i])[j,0]
    assert abs(direct/cb-1)<tol
    # Test TWO independently selected Pf chart tails without changing matrix.
    second=None
    for i1 in order[:-2]:
        o2=[k for k in order if k!=i1 and k!=j]+[i1,j]
        try: r2=rank2(A,o2)
        except np.linalg.LinAlgError: continue
        if abs(r2[2])>1e-3*abs(rr[2]): second=r2; break
    assert second is not None
    cols=[0,1,2,3,i,j]; M=selected(rr,cols); M2=selected(second,cols)
    rel=float(np.linalg.norm(M-M2)/np.linalg.norm(M))
    assert rel<1e-9
    # Full native source columns at original site 0, convert M^-1 C => D^-1.
    orig=list(range(12)); Cprop=np.einsum('ab,bc->ac',selected(rr,orig),C[np.ix_(orig,orig)])
    assert np.linalg.norm(Cprop)>0
    assert np.linalg.norm(np.einsum('ab,bc->ac',D,Cprop))/np.linalg.norm(Cprop)<1e-12
    # Nonzero det side checks against an independent regular solve; no eps threshold semantics.
    neigh=[]
    for step in [-1e-4,1e-4,4-q]:
        b,db=m(q+step); r=rank2(b,complete_pivots(b,2)[0]); pf1=pf(b)
        err=abs(r[2]*r[3]/pf1-1); assert err<1e-8
        src=np.eye(N,dtype=complex)[:,orig]
        rprop=np.einsum('ab,bc->ac',selected(r,orig),C[np.ix_(orig,orig)])
        x=solve(db,src); err2=np.linalg.norm(rprop-pf1*x)/np.linalg.norm(rprop)
        assert err2<1e-7
        p=phase*pf1
        assert abs(p.imag)<1e-8*abs(p)
        neigh.append(dict(q=q+step,relative_source=float(err2),relative_pf=float(err),oriented_sign=int(np.sign(p.real))))
    assert neigh[0]['oriented_sign']!=neigh[1]['oriented_sign'] and neigh[-1]['oriented_sign']==1
    print(json.dumps(dict(scope='native N2 Wilson-Majorana selected cofactor columns; no Ward times, no chains; finite numeric rank indication only',
        q=q0,mass=q0-4,Msmall_singular=[float(x) for x in sig[-3:]],tail_abs=float(abs(rr[3])),
        independent_minor_relative=float(abs(direct/cb-1)),alternate_chart_relative=rel,
        selected_source_norm=float(np.linalg.norm(Cprop)),selected_root_source_relative_residual=float(np.linalg.norm(np.einsum('ab,bc->ac',D,Cprop))/np.linalg.norm(Cprop)),
        original_seed=173,opposite_sides=neigh,exact_integer_minor_checks=exact_test()),indent=2))
if __name__=='__main__':main()

