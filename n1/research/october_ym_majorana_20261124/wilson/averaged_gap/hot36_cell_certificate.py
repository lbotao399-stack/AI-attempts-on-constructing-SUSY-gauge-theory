"""Certify the true October Neumann cell with integer residuals at the registered hot field."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, isqrt
import hashlib
import json
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix

from hot36_patch_readout import FIELD_HASH, SIDE, STRIDES
from sharp_flat_crossover import q_bounds

C = 2**29
V = 2**29
LIMIT = 2**63-1
SITES = sorted(product((-1,0,1),repeat=4),key=lambda v:(sum(map(abs,v)),v))


def nearest(n, d):
    return (n+d//2)//d


def rot(q):
    ratios=[float(x).as_integer_ratio() for x in q]
    den=max(d for _,d in ratios)
    w,x,y,z=[n*(den//d) for n,d in ratios]
    sq=w*w+x*x+y*y+z*z
    if sq==0:
        raise ValueError("Zero input quaternion")
    raw=[sq-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y),
         2*(x*y+w*z),sq-2*(x*x+z*z),2*(y*z-w*x),
         2*(x*z-w*y),2*(y*z+w*x),sq-2*(x*x+y*y)]
    return np.array([nearest(C*a,sq) for a in raw],dtype=np.int64).reshape(3,3)


def quantized(field):
    fine=list(product(range(9),repeat=4))
    index={v:i for i,v in enumerate(fine)}
    ii,jj,data=[],[],[]
    diagonal=np.zeros(len(fine),dtype=np.int64)
    edge={}
    for pos in fine:
        i=index[pos]
        for axis in range(4):
            if pos[axis]==8:
                continue
            nx=list(pos); nx[axis]+=1
            j=index[tuple(nx)]
            R=rot(field[int((np.array(pos)+5)@STRIDES),axis])
            edge[pos,axis]=R
            diagonal[i]+=C//2
            diagonal[j]+=C//2
            for k,l in product(range(3),repeat=2):
                for source,target in [(3*i+k,3*j+l),(3*j+l,3*i+k)]:
                    ii.append(source); jj.append(target); data.append(nearest(-int(R[k,l]),2))
    mass=nearest(-C,2592)
    for i,diag in enumerate(diagonal):
        for k in range(3):
            ii.append(3*i+k); jj.append(3*i+k); data.append(diag+mass)
    K=coo_matrix((data,(ii,jj)),shape=(19683,19683),dtype=np.int64).tocsr()
    ii,jj,data=[],[],[]
    for i,v in enumerate(SITES):
        center=4+3*np.array(v)
        T={}
        for w in SITES:
            pos=center+np.array(w)
            if not any(w):
                out=np.eye(3,dtype=np.int64)*C
            else:
                total=np.zeros((3,3),dtype=np.int64)
                count=sum(map(abs,w))
                # Each integer in the four 3x3 products is at most 2*C in modulus.
                assert 4*3*2*C*C < LIMIT
                for axis,shift in enumerate(w):
                    if shift:
                        a=w[:axis]+(0,)+w[axis+1:]
                        R=edge[tuple(np.minimum(pos,center+np.array(a))),axis]
                        assert maxabs(T[a]) <= 2*C and maxabs(R)<=C
                        total+=T[a]@(R if shift>0 else R.T)
                out=nearest(total,C*count)
            T[w]=out
            j=index[tuple(pos)]
            for k,l in product(range(3),repeat=2):
                ii.append(3*i+k); jj.append(3*j+l); data.append(nearest(int(out[k,l]),9))
    Q=coo_matrix((data,(ii,jj)),shape=(243,19683),dtype=np.int64).tocsr()
    return K,Q


def maxabs(x):
    return max(abs(int(x.max())),abs(int(x.min())))


def dot(a,x):
    if hasattr(a,"tocsr"):
        # At most 243 entries per row, each safely below 2**33.
        assert a.shape[1]<=19683 and maxabs(a.data)<2**33
        one=int(np.asarray(abs(a).sum(axis=1)).max())
    else:
        assert a.shape[1]*maxabs(a) < LIMIT
        one=int(abs(a).sum(axis=1).max())
    if one*maxabs(x)>=LIMIT//2:
        raise ArithmeticError("Unproved fixed-point product range")
    return a@x


def frob_upper(x):
    # Accumulate the sum of squares in 64-bit chunks with a checked bound,
    # or fall back to Python integers where one square can fill a chunk.
    limit=maxabs(x)
    if not limit:
        return 0
    flat=np.ravel(x)
    count=LIMIT//(limit*limit)
    if count<2:
        total=sum(int(a)**2 for a in flat)
    else:
        total=sum(int(v@v) for j in range(0,len(flat),count) if (v:=flat[j:j+count]).size)
    return isqrt(total)+1


def transport_upper(test):
    # After the site tags are fixed, every edge appearing once pays b.
    # The remaining paired edges are rotations of norm one.
    b=F(31,100)
    assert q_bounds(F(91,25))[1] < b
    labels={}; paths=[]
    for v in SITES:
        ends=[]
        for order in permutations(i for i,k in enumerate(v) if k):
            src=[0]*4; mask=0
            for i in order:
                e=(tuple(src),i,v[i])
                mask |= 1 << labels.setdefault(e,len(labels))
                src[i]+=v[i]
            ends.append(mask)
        paths.append(ends)
    counts=Counter()
    norms=[isqrt(sum(int(t)**2 for t in row))+1 for row in test.reshape(81,3)]
    for i,ps in enumerate(paths):
        for j,ts in enumerate(paths):
            f=norms[i]*norms[j]*(24//len(ps))*(24//len(ts))
            for p in ps:
                for t in ts:
                    counts[(p^t).bit_count()]+=f
    return sum(n*b**k for k,n in counts.items())/(81*24**2*sum(int(t)**2 for t in test))


def certify(field,trial):
    K,Q=quantized(field); QT=Q.T.tocsr()
    X=np.rint(trial*V).astype(np.int64)
    qx=dot(Q,X)
    Y=nearest(qx,C)
    assert maxabs(Y)<2*V
    rhs=QT.toarray()*V
    r1,r2=dot(K,X),dot(QT,Y)
    assert maxabs(r1)+maxabs(r2)+maxabs(rhs)<LIMIT
    residual=r1+r2-rhs
    # Uniform entry quantization, certified in the accompanying proof.
    eq,ek=F(27,C),F(25,C)
    nx=F(frob_upper(X),V)
    er=(F(frob_upper(residual),C*V)+(ek+(2+eq)*eq)*nx+16*eq
        +(1+eq)*F(243,2*V))
    h=F(2,49)-F(1,2592)
    err=3*(er/h+eq*nx+F(243,2*V))
    assert err < F(1,1000), (float(err),float(er),float(nx),frob_upper(residual)/(C*V),maxabs(X))
    # B/(2V) is the exact symmetric rounded trial Schur matrix.
    B=6*V*np.eye(243,dtype=np.int64)-3*(Y+Y.T)
    step=F(1819,4096)
    proposal=np.linalg.cholesky(B.astype(float)/(2*V)-float(step)*np.eye(243))
    L=np.rint(proposal*V).astype(np.int64)
    chol=dot(L,L.T)
    gap=int(step*2*V*V)
    assert maxabs(B)*V+gap+2*maxabs(chol)<LIMIT
    rem=B*V-gap*np.eye(243,dtype=np.int64)-2*chol
    assert 243*maxabs(rem)<LIMIT
    lower=step-F(int(abs(rem).sum(axis=1).max()),2*V*V)-err
    _,unit=np.linalg.eigh(B.astype(float))
    j=np.rint(unit[:,0]*V).astype(np.int64)
    denom=sum(int(x)**2 for x in j)
    ray=F(sum(int(x)*int(y) for x,y in zip(j,dot(B,j))),2*V*denom)
    gram=transport_upper(j)
    upper=ray+err+gram
    assert F(443,1000)<lower<=upper<F(1,2)
    return dict(links_sha256=FIELD_HASH,mass="-1/2592",z="91/25",intermediate_root=[3]*4,
                certified_lower=str(lower),certified_upper=str(upper),schur_error=str(err),
                mean_gram_rayleigh_upper=str(gram),first_rayleigh=str(ray),
                decimal_enclosure_millionths=[lower.numerator*10**6//lower.denominator,
                    -((-upper.numerator*10**6)//upper.denominator)])


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("links",type=Path)
    parser.add_argument("trial",type=Path)
    args=parser.parse_args()
    with args.links.open("rb") as src:
        if hashlib.file_digest(src,"sha256").hexdigest()!=FIELD_HASH:
            raise ValueError("Wrong saved fine field")
    field=np.memmap(args.links,dtype="<f8",mode="r",shape=(SIDE**4,4,4))
    trial=np.load(args.trial,mmap_mode="r",allow_pickle=False)
    assert trial.shape==(19683,243) and np.isfinite(trial).all() and np.max(np.abs(trial))<1
    print(json.dumps(certify(field,trial),indent=2))
