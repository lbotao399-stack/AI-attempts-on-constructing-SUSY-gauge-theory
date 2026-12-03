"""Measure the heavy Wilson square on a three-site-wide Dirichlet input patch."""
from itertools import product
import argparse
import json
import struct
from pathlib import Path

import numpy as np


PERM = ((0,1,2,3),(3,2,1,0),(3,2,1,0),(2,3,0,1))
PHASE = ((0,0,2,2),(1,1,3,3),(0,2,2,0),(1,3,3,1))
GAMMA = np.zeros((4,4,4),dtype=complex)
for mu in range(4):
    GAMMA[mu,np.arange(4),PERM[mu]] = 1j**np.array(PHASE[mu])
POINTS = list(product(range(-1,2),repeat=4))


def open_field(path):
    with path.open('rb') as f:
        nc,*dims=struct.unpack('>5I',f.read(20))
        plaquette,=struct.unpack('>d',f.read(8))
    n=dims[0]
    assert nc==2 and dims==[n]*4 and n>=6 and n%2==0 and -1<=plaquette<=1
    assert path.stat().st_size==28+128*n**4
    return np.memmap(path,dtype='>f8',offset=28,shape=(*dims,4,4),mode='r')


def rotation(q):
    w,x,y,z = q / np.linalg.norm(q)
    v=np.array((x,y,z))
    cross=np.array(((0,-z,y),(z,0,-x),(-y,x,0)))
    return (2*w*w-1)*np.eye(3)+2*np.outer(v,v)+2*w*cross


def stencil(field, center, integer_scale=None):
    if integer_scale is not None:
        from verify_heavy_patch_witness import rotation_floor, SCALE
        from math import isqrt
        assert SCALE % integer_scale == 0
    n=field.shape[0]
    rows={}
    def add(y,col,block):
        rows.setdefault(tuple(y),[]).append((col,block))
    for col,offset in enumerate(POINTS):
        pos=(np.array(center)+offset)%n
        diagonal=(7*np.sqrt(2)/4 if integer_scale is None else isqrt(98*integer_scale**2)//2)
        add(pos,col,diagonal*np.eye(12))
        for mu in range(4):
            for sign in (1,-1):
                out=pos.copy()
                out[mu]=(out[mu]+sign)%n
                tail=out if sign<0 else pos
                q=np.array(field[tuple(tail)+(mu,)])*[1,-1,1,-1]
                if integer_scale is None:
                    transport=rotation(q)
                else:
                    raw=field[tuple(tail)+(mu,)]
                    transport=np.array(rotation_floor(raw),dtype=np.int64)//(SCALE//integer_scale)
                if sign>0:
                    transport=transport.T
                seam=-1 if mu==0 and tail[0]==n-1 else 1
                factor=-seam/2 if integer_scale is None else -seam
                block=factor*np.kron(np.eye(4)+sign*GAMMA[mu],transport)
                add(out,col,block)
    return rows


def square_blocks(rows):
    # Sum D[out,inputs]^* D[out,inputs], retaining the one-hop output halo.
    n=len(POINTS)
    square=np.zeros((n,12,n,12),dtype=complex)
    for row in rows.values():
        idx=np.array([j for j,_ in row])
        blocks=np.concatenate([block for _,block in row],axis=1)
        contribution=np.einsum('ki,kj->ij',blocks.conj(),blocks,optimize=False).reshape(len(row),12,len(row),12)
        for a,j in enumerate(idx):
            for b,k in enumerate(idx):
                square[j,:,k,:]+=contribution[a,:,b,:]
    return square.reshape(12*n,12*n)


def measure(field,center,save=None):
    rows=stencil(field,center)
    square=square_blocks(rows)
    if save:
        eigenvalues,vectors=np.linalg.eigh(square)
        vector=vectors[:,0]
        residual=float(np.linalg.norm(np.einsum('ij,j->i',square,vector)-eigenvalues[0]*vector))
        rayleigh=float(sum(np.linalg.norm(sum(block@vector[12*j:12*j+12] for j,block in row))**2
                           for row in rows.values())/np.linalg.norm(vector)**2)
    else:
        eigenvalues=np.linalg.eigvalsh(square)
        residual=None
        rayleigh=None
    if save:
        links=set()
        n=field.shape[0]
        for offset in POINTS:
            y=(np.array(center)+offset)%n
            for mu in range(4):
                prev=y.copy(); prev[mu]=(prev[mu]-1)%n
                links.add((*y,mu)); links.add((*prev,mu))
        keys=sorted(links)
        np.savez_compressed(save,center=center,period=n,keys=np.array(keys,dtype='i2'),
                            archive_links=np.array([field[k] for k in keys],dtype='>f8'),vr=np.rint(16384*vector.real).astype('i4'),
                            vi=np.rint(16384*vector.imag).astype('i4'))
    return dict(center=list(map(int,center)),rayleigh=rayleigh,residual=residual,
                least=float(eigenvalues[0]),below_two=int((eigenvalues<2).sum()),
                below_floor=int((eigenvalues<33/16).sum()))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('field',type=Path)
    parser.add_argument('center',type=int,nargs=4)
    parser.add_argument('--save',type=Path)
    args=parser.parse_args()
    field=open_field(args.field)
    print(json.dumps(measure(field,args.center,args.save)))
