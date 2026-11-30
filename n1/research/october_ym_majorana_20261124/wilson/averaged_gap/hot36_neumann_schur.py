"""Assemble the physical first row and Neumann fine form of a single hot36 cell."""
import argparse
import hashlib
import json
from itertools import product
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix

from hot36_patch_readout import FIELD_HASH, SIDE, link, rotations


def operators(field):
    fine = np.array(list(product(range(9),repeat=4)))
    indices = np.arange(len(fine))
    coord = np.arange(3)
    diagonal = np.zeros(3*len(fine))
    ii,jj,values=[],[],[]
    for axis in range(4):
        mask = fine[:,axis] < 8
        start = indices[mask]
        end = start+9**(3-axis)
        blocks = rotations(link(field,fine[mask]+5,axis)).reshape(-1,3,3)
        r = 3*start[:,None,None]+coord[None,:,None]+np.zeros((1,1,3),dtype=int)
        c = 3*end[:,None,None]+coord[None,None,:]+np.zeros((1,3,1),dtype=int)
        for rows, cols in [(r,c),(c,r)]:
            ii.extend(rows.ravel()); jj.extend(cols.ravel())
            values.extend(-.5*blocks.ravel())
        diagonal[(3*start[:,None]+coord).ravel()] += .5
        diagonal[(3*end[:,None]+coord).ravel()] += .5
    ii.extend(np.arange(len(diagonal))); jj.extend(np.arange(len(diagonal))); values.extend(diagonal)
    kinetic=coo_matrix((values,(ii,jj)),shape=(len(diagonal),len(diagonal))).tocsr()

    offsets = sorted(product((-1,0,1),repeat=4),key=lambda v:(sum(map(abs,v)),v))
    rows,cols,entries=[],[],[]
    for i,v in enumerate(offsets):
        center = 9+3*np.array(v)
        paths = {}
        for w in offsets:
            x = center+np.array(w)
            if not any(w):
                mean=np.eye(3)
            else:
                last=[]
                for axis,shift in enumerate(w):
                    if shift:
                        a = w[:axis]+(0,)+w[axis+1:]
                        lower = np.minimum(x,center+np.array(a))
                        rotation = rotations(link(field,lower[None,:],axis)).reshape(3,3)
                        last.append(paths[a]@(rotation if shift>0 else rotation.T))
                mean=sum(last)/len(last)
            paths[w]=mean
            j=np.ravel_multi_index(tuple(x-5),(9,)*4)
            for r in range(3):
                for c in range(3):
                    rows.append(3*i+r); cols.append(3*j+c); entries.append(mean[r,c]/9)
    Q=coo_matrix((entries,(rows,cols)),shape=(243,19683)).tocsr()
    return kinetic,Q


def schur(field,trial_path=None):
    kinetic,Q=operators(field)
    QT=Q.T.tocsr()
    m=-1/2592
    def apply_H(x):
        return kinetic@x+m*x+QT@(Q@x)
    result=np.eye(243)*3
    worst_residual=0.
    if trial_path is not None:
        trial=np.lib.format.open_memmap(trial_path,mode="w+",dtype="<f8",shape=(19683,243))
    for k in range(0,243,12):
        rhs=QT[:,k:k+12].toarray(order='C')
        x=np.zeros_like(rhs)
        r=rhs.copy()
        p=r.copy()
        rr=np.sum(r*r,axis=0)
        for j in range(420):
            h=apply_H(p)
            alpha=rr/np.sum(p*h,axis=0)
            x+=p*alpha
            r-=h*alpha
            next_rr=np.sum(r*r,axis=0)
            if np.max(next_rr) < 1e-24:
                break
            p=r+p*(next_rr/rr)
            rr=next_rr
        else:
            raise ArithmeticError("Block of independent CG columns failed to converge")
        worst_residual=max(worst_residual,np.linalg.norm(apply_H(x)-rhs,axis=0).max())
        result[:,k:k+12]-=3*(Q@x)
        if trial_path is not None:
            trial[:,k:k+12]=x
    asymmetry=np.max(np.abs(result-result.T))
    if worst_residual>2e-12 or asymmetry>1e-11:
        raise ArithmeticError("First-block reconstruction residual too large")
    return (result+result.T)/2,float(worst_residual),float(asymmetry)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("links",type=Path)
    cli.add_argument("output",type=Path)
    cli.add_argument("--trial",type=Path,help="Save inverse columns for integer verification")
    args=cli.parse_args()
    with args.links.open("rb") as f:
        if hashlib.file_digest(f,"sha256").hexdigest()!=FIELD_HASH:
            raise ValueError("Wrong saved fine field")
    raw=np.memmap(args.links,dtype="<f8",mode="r",shape=(SIDE**4,4,4))
    base,residual,asymmetry=schur(raw,args.trial)
    np.savez(args.output,base=base,field_hash=FIELD_HASH,root=[3]*4,mass="-1/2592",
             residual=residual,asymmetry=asymmetry)
    print(json.dumps(dict(smallest=float(np.linalg.eigvalsh(base)[0]),
                          worst_residual=residual,asymmetry=asymmetry)))
