"""Exact 3^4 original-site Green functions and clovers; independent N=32 harmonic check."""
from fractions import Fraction as F
from itertools import product, combinations
from functools import reduce
from math import lcm
import numpy as np


def spatial_test():
    n=3
    sites=list(product(range(n),repeat=4))
    pos={v:i for i,v in enumerate(sites)}
    size=len(sites)
    ident=np.eye(size,dtype=np.int64)
    eye4=np.eye(4)
    def shifts(thermal):
        out=[]
        for d in range(4):
            a=np.zeros_like(ident)
            for i,p in enumerate(sites):
                q=list(p)
                q[d]=(q[d]+1)%n
                a[i,pos[tuple(q)]]= -1 if thermal and d==0 and q[d]==0 else 1
            out.append(a)
        return out
    pshift=shifts(False)
    fshift=shifts(True)
    # At side three, each spatial cubic orbit is specified by the number of
    # nonzero coordinates. Solve the 12 rational rows and prove every original row.
    def verified_solution(matrix,b):
        from sympy import Matrix
        classes=[(p[0],sum(t!=0 for t in p[1:])) for p in sites]
        keys=sorted(set(classes))
        sectors=[[i for i,c in enumerate(classes) if c==key] for key in keys]
        reduced=Matrix([[int(sum(matrix[rows[0],j] for j in cols)) for cols in sectors]
                        for rows in sectors])
        vals=reduced.inv()*Matrix([int(b[rows[0]]) for rows in sectors])
        parts=[F(vals[keys.index(c)]) for c in classes]
        common=reduce(lcm,(u.denominator for u in parts))
        numer=np.array([u.numerator*(common//u.denominator) for u in parts],dtype=object)
        assert np.array_equal(matrix.astype(object)@numer,b.astype(object)*common)
        return numer,common
    delta=ident[:,0]
    W=8*ident-sum(a+a.T for a in fshift)
    grad=[a-a.T for a in fshift]
    inv,den=verified_solution(W@W-sum(d@d for d in grad),4*delta)
    spin_coeff=np.stack([W@inv]+[-d@inv for d in grad],axis=1)
    den*=2
    laplace=8*ident-sum(a+a.T for a in pshift)
    # One-dimensional constant eigenspace. The zero-mean pseudoinverse g solves
    # V Δg=Vδ-1 exactly; J lifts only the constant eigenvalue in this solve.
    green,gden=verified_solution(size*laplace+np.ones_like(ident),size*delta-1)
    assert sum(green)==0
    greens=np.array([[green[pos[tuple((a-b)%n for a,b in zip(s,t))]] for t in sites]
                     for s in sites],dtype=object)
    planes=list(combinations(range(4),2))
    magnetic=list(combinations(range(1,4),2))
    # Four positively oriented plaquettes based at the site; rows denote their
    # curls with the translated source site. Use integral numerators (4*clover).
    curls={}
    for a,b in planes:
        avg=(ident+pshift[a].T)@(ident+pshift[b].T)
        curls[a,b]=[avg@(pshift[a]-ident) if k==b else -avg@(pshift[b]-ident) if k==a
                    else np.zeros_like(ident) for k in range(4)]
    Q={}
    qden=16*gden*3*size
    for p,b in product(planes,magnetic):
        curlp,curlb=curls[p],curls[b]
        col=sum(curlp[k]@(greens@curlb[k][0]) for k in set(p).intersection(b))
        if isinstance(col,int):
            col=np.zeros(size,dtype=object)
        Q[p,b]=3*size*col+16*gden*(p==b)
    pauli=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
    g=[np.kron(pauli[0],np.eye(2))]+[np.kron(pauli[1],s) for s in pauli]
    charge=g[0]@g[2]
    assert np.array_equal(charge.T,-charge)
    def lifted(t,pos_xyz):
        idx=pos[(t%n,*pos_xyz)]
        return spin_coeff[idx]*(-1 if (t//n)%2 else 1)
    from pathlib import Path
    from runpy import run_path
    matrix = run_path(str(Path(__file__).with_name("ward_matrix.py")))["matrix"]
    for t in (0,1,2):
        ans=np.zeros((2,3),dtype=object)
        for a,b in planes:
            spin=g[a]@g[b]
            for r,s in magnetic:
                source_gamma=g[r]@g[s]
                bar=charge.conj().T@source_gamma.T@charge
                assert np.array_equal(bar,-source_gamma)
                body=Q[(a,b),(r,s)]
                vertices=(-spin@g[0],g[b] if a==0 else 0*eye4,spin)
                raw=np.array([[[np.trace(proj@v@op@bar)/4 for op in [eye4]+g]
                               for v in vertices] for proj in [eye4,g[0]]])
                tr=raw.real.astype(int)
                assert np.array_equal(tr,raw)
                for xyz in product(range(n),repeat=3):
                    v=body[pos[(t,*xyz)]]
                    vp=body[pos[((t+1)%n,*xyz)]]
                    vm=body[pos[((t-1)%n,*xyz)]]
                    curr=v*(lifted(t+1,xyz)-lifted(t-1,xyz))+(vp-vm)*lifted(t,xyz)
                    mass=2*v*lifted(t,xyz)
                    for op in range(3):
                        ans[:,op]+=tr[:,op,:]@(mass if op==2 else curr)
        exact=[[F(int(a),2*den*qden) for a in row] for row in ans]
        assert np.allclose(np.array(exact,dtype=float),matrix(n,t,0),rtol=1e-11,atol=3e-15)
        if t==1:
            print("Exact 3^4 current and mass rows at t=1",[[str(a) for a in row] for row in exact])
    print("PASS all six real-space entries at t=0,1,2 including the antiperiodic cut")


def harmonic():
    n,t=32,15
    for m in (F(0),-F(1,5800),-F(1,6000)):
        s=1+m
        gp=lambda t:s**(n-1-t)/(1+s**n)
        gm=lambda t:-s**(t-1)/(1+s**n)
        for g,sign in ((gp,1),(gm,-1)):
            assert -sign*(g(t+1)-g(t-1))/2==(s-1/s)*g(t)/2
        if m==0:
            assert (gp(t)-gm(t))/(2*n**4)==F(1,2*n**4)
    print("PASS exact periodic constant-curvature mode, signed thermal Green function and two-bond divergence")


if __name__=='__main__':
    spatial_test()
    harmonic()
