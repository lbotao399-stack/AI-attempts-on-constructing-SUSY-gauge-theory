"""Integrate October predictor offsets and centered bond noises on a saved period-36 Wilson field."""
import argparse
import hashlib
import json
from fractions import Fraction
from itertools import product
from pathlib import Path

import numpy as np

from october_cell_gram import cell_gram
from sharp_flat_crossover import q_bounds
from certify_bloch_gap import bessel_bounds


SIDE = 36
RADIUS = 21
STRIDES = np.array([SIDE**i for i in range(4)])
OFFSETS = np.array(list(product(range(-4,5),repeat=4)))
ROLL_COUNTS = np.array([1,4,10,16,19,16,10,4,1])
WEIGHTS = np.prod(ROLL_COUNTS[OFFSETS+4],axis=1)/81**4
ORIGIN = next(i for i,x in enumerate(OFFSETS) if not np.any(x))
FIELD_HASH = "6accf78f11fd4186aa4b76fc030b407fb23ba8e73fd41f020b4dd7203a5e5b29"


def conj(q):
    return q*np.array([1.,-1.,-1.,-1.])


def times(q, r):
    q,r = np.broadcast_arrays(q,r)
    p = np.empty_like(q)
    p[...,0] = q[...,0]*r[...,0]-np.sum(q[...,1:]*r[...,1:],axis=-1)
    p[...,1:] = q[...,0,None]*r[...,1:]+r[...,0,None]*q[...,1:]+np.cross(q[...,1:],r[...,1:])
    return p


def link(field, pos, axis):
    q = field[(pos%SIDE)@STRIDES,axis]
    return q/np.linalg.norm(q,axis=-1,keepdims=True)


def axial_frame(field, center, pivot, order):
    """Reuse all prefixes of the original coordinate-ordered axial paths."""
    pos = (center+pivot)[None,:]
    transport = np.array([[1.,0.,0.,0.]])
    for axis in order:
        target = center[axis]
        origin = pos[:,axis].copy()
        # The axis has not yet been visited. Entire prefix shares this coordinate.
        assert np.all(origin==origin[0])
        for _ in range(abs(int(target-origin[0]))):
            if target < origin[0]:
                pos[:,axis] -= 1
                transport = times(transport,conj(link(field,pos,axis)))
            else:
                transport = times(transport,link(field,pos,axis))
                pos[:,axis] += 1
        locations, routes = [pos.copy()], [transport.copy()]
        for direction in (-1,1):
            at, route = pos.copy(), transport.copy()
            for _ in range(4):
                if direction < 0:
                    at[:,axis] -= 1
                    route = times(route,conj(link(field,at,axis)))
                else:
                    route = times(route,link(field,at,axis))
                    at[:,axis] += 1
                locations.append(at.copy())
                routes.append(route.copy())
        pos,transport = np.concatenate(locations),np.concatenate(routes)
    index = np.ravel_multi_index(tuple((pos-center+4).T),(9,9,9,9))
    ordered=np.empty_like(transport)
    ordered[index]=transport
    return times(conj(ordered[ORIGIN]),ordered)


def rotations(q):
    w,x,y,z = q.T
    return np.stack((1-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y),
                     2*(x*y+w*z),1-2*(x*x+z*z),2*(y*z-w*x),
                     2*(x*z-w*y),2*(y*z+w*x),1-2*(x*x+y*y)),axis=1)


def trial(field, rng, b, d):
    origin = np.array([3,3,3,3])
    sites = list(product((-1,0,1),repeat=4))
    frames={}
    for v in sites:
        pivot=rng.integers(-RADIUS,RADIUS+1,size=4)
        order=rng.permutation(4)
        frames[v]=axial_frame(field,3*(origin+v),pivot,order)
    min_cost=2.
    def bond(a,v):
        nonlocal min_cost
        axis=next(i for i in range(4) if a[i]!=v[i])
        inverse=v[axis]<0
        start,end=(v,a) if inverse else (a,v)
        at = 3*(origin+start)+OFFSETS
        connector = frames[start]
        for _ in range(3):
            connector=times(connector,link(field,at,axis))
            at[:,axis]+=1
        connector=times(connector,conj(frames[end]))
        cost=1-np.linalg.norm(WEIGHTS@connector)
        min_cost=min(min_cost,cost)
        if cost <= 1/2048 + 1e-7:
            raise ValueError("The exhibited predictor cutoff cannot decide this numeric branch")
        rot=rotations(connector)
        mean=(WEIGHTS@rot).reshape(3,3)
        covariance=(rot.T@(WEIGHTS[:,None]*rot)).reshape(3,3,3,3)
        def twirl(A):
            isotropic=np.eye(3)*(np.trace(A)/3)
            return isotropic + b*(A-A.T)/2+d*((A+A.T)/2-isotropic)
        def second(A):
            if inverse:
                return twirl(np.einsum("iajb,ab->ij",covariance,A))
            return np.einsum("aibj,ab->ij",covariance,twirl(A))
        return b*(mean.T if inverse else mean),second

    _, gram=cell_gram(bond)
    return gram,min_cost


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("links",type=Path)
    parser.add_argument("--draws",type=int,default=4)
    parser.add_argument("--seed",type=int,default=30003601)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--first-schur",type=Path,help="Numerical Neumann base from hot36_neumann_schur.py")
    args=parser.parse_args()
    if args.draws < 1:
        parser.error("--draws must be positive")
    with args.links.open("rb") as f:
        if hashlib.file_digest(f,"sha256").hexdigest()!=FIELD_HASH:
            raise ValueError("Wrong saved fine field")
    field=np.memmap(args.links,dtype="<f8",mode="r",shape=(SIDE**4,4,4))
    z=Fraction(91,25)
    b=float(sum(q_bounds(z))/2)
    lo1,hi1=bessel_bounds(1,z)
    lo5,hi5=bessel_bounds(5,z)
    d=float((lo5/hi1+hi5/lo1)/2)
    rng=np.random.Generator(np.random.PCG64(args.seed))
    base=None
    if args.first_schur is not None:
        with np.load(args.first_schur,allow_pickle=False) as archive:
            if (str(archive["field_hash"])!=FIELD_HASH or str(archive["mass"])!="-1/2592"
                    or archive["root"].tolist()!=[3]*4 or archive["base"].shape!=(243,243)):
                raise ValueError("First Schur input disagrees with the fine field, mass or cell")
            base=archive["base"]
    total=np.zeros((243,243))
    rows=[]
    for i in range(args.draws):
        gram,cost=trial(field,rng,b,d)
        if not np.allclose(gram,gram.T,rtol=0,atol=1e-13):
            raise ArithmeticError("Cell Gram lost symmetry")
        total+=gram
        eigen=np.linalg.eigvalsh(total/(i+1))
        rows.append(dict(draw=i+1,min_bond_cost=cost,mean_min=float(eigen[0]),
                         mean_max=float(eigen[-1]),mean_trace=float(eigen.sum())))
        if base is not None:
            rows[-1]["mean_neumann_min"]=float(np.linalg.eigvalsh(base+total/(i+1))[0])
        if i+1 in (1,4,16,args.draws):
            print(rows[-1],flush=True)
    report=dict(links_sha256=FIELD_HASH,fine_side=36,intermediate_side=12,patch_J=4,
                stiffness="91/25",intermediate_root=[3]*4,site_tag_seed=args.seed,
                numpy=np.__version__,rows=rows)
    if base is not None:
        report.update(test_mass="-1/2592",base_min=float(np.linalg.eigvalsh(base)[0]))
    args.output.write_text(json.dumps(report,indent=2)+"\n")


if __name__=="__main__":
    main()
