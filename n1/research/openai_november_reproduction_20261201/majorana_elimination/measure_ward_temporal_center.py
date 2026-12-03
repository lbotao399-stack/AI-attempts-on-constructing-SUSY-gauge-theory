"""Enclose all Wilson temporal layer fields on a big-endian HiRep SU(2) file."""
import argparse
from fractions import Fraction as F
import hashlib
from itertools import combinations
import json
from pathlib import Path
import struct

import numpy as np

SCALE = 4096
UNITS = 65536


def multiply(a, b):
    w,x,y,z = np.moveaxis(a,-1,0)
    t,i,j,k = np.moveaxis(b,-1,0)
    return np.stack((w*t-x*i-y*j-z*k, w*i+x*t+y*k-z*j,
                     w*j-x*k+y*t+z*i, w*k+x*j-y*i+z*t),axis=-1)


def surface_prices(faces, rounds):
    """Raise the minimum price while lowering the price of every closed surface."""
    # Each link flip gives a realizable six-face surface. Its cost also
    # bounds how far any per-face lower certificate could possibly rise.
    star = None
    for mu in range(4):
        total = np.zeros_like(faces[0,1])
        for nu in range(4):
            if mu != nu:
                face = faces[tuple(sorted((mu,nu)))]
                total += face + np.roll(face,1,axis=nu)
        least = int(total.min())
        star = least if star is None else min(star,least)
    prices = faces
    floors = []
    for _ in range(rounds):
        change = {plane:np.zeros_like(face) for plane,face in prices.items()}
        for axes in combinations(range(4),3):
            entries = []
            for shift in axes:
                plane = tuple(axis for axis in axes if axis!=shift)
                near = prices[plane]
                entries.extend((near,np.roll(near,-1,axis=shift)))
            low,second = np.minimum(entries[0],entries[1]),np.maximum(entries[0],entries[1])
            for entry in entries[2:]:
                second = np.minimum(second,np.maximum(low,entry))
                low = np.minimum(low,entry)
            transfer = (second-low)//2
            for i,shift in enumerate(axes):
                plane = tuple(axis for axis in axes if axis!=shift)
                near,far = entries[2*i:2*i+2]
                change[plane] += np.where(near==low,transfer,-transfer)
                change[plane] += np.roll(np.where(far==low,transfer,-transfer),1,axis=shift)
        prices = {p:face+change[p]//4 for p,face in prices.items()}
        # Per-face increments lie between minus and plus a quarter of
        # the sum of four half-ranges. Guard integer range before reuse.
        floor = min(int(face.min()) for face in prices.values())
        assert max(max(abs(int(face.max())),abs(int(face.min()))) for face in prices.values()) < 2**26
        floors.append(floor)
    return dict(least_star_sum=star,redistributed_floors=floors)


def count_curvature(vectors):
    """Count thresholds of the smallest singular value of the stacked adjoint differences."""
    entries = {}
    for scope,selected in (('spatial',[v for (mu,_),v in vectors.items() if mu>0]),
                           ('all',list(vectors.values()))):
        x,y,z = np.moveaxis(np.stack(selected),-1,0)
        xx,yy,zz = ((a*a).sum(axis=0) for a in (x,y,z))
        xy,xz,yz = (-(a*b).sum(axis=0) for a,b in ((x,y),(x,z),(y,z)))
        entries[scope] = []
        for j in range(11):
            # True squared singular values on rounded inputs are eigenvalues
            # of H/4096, where H is the sum of the cross-product Grams.
            # Check H-16j² I > 0 by integer leading principal minors.
            a,b,c = yy+zz-16*j*j, xx+zz-16*j*j, xx+yy-16*j*j
            minor = a*b-xy*xy
            det = minor*c + 2*xy*xz*yz - a*yz*yz - b*xz*xz
            entries[scope].append(int(np.count_nonzero((a>0)&(minor>0)&(det>0))))
    return entries


def measure(path, rounds=0, curvature=False):
    with path.open('rb') as file:
        colors,*dims,plaquette = struct.unpack('>5Id',file.read(28))
        file.seek(0)
        digest = hashlib.file_digest(file,'sha256').hexdigest()
    n = dims[0]
    assert colors==2 and 2<=n<=96 and dims==[n]*4 and path.stat().st_size==28+128*n**4
    field = np.memmap(path,dtype='>f8',offset=28,shape=(*dims,4,4),mode='r')
    def layer(time):
        data = field[time]
        assert np.isfinite(data).all() and np.max(np.abs(data)) < 2
        result = np.rint(SCALE*data).astype(np.int64)
        norm2 = (result*result).sum(axis=-1)
        assert norm2.min()>=(SCALE-2)**2 and norm2.max()<=(SCALE+2)**2
        # The (w,-i,j,-k) reader differs by a common proper rotation of
        # the imaginary coordinates, preserving scalar plaquette products.
        return result

    # Rounding four components moves a raw link by at most 1/SCALE.
    # Normalization changes the rounded link by at most 4/SCALE in total.
    error = 4*F(4,SCALE)*(1+F(2,SCALE))**3 + F(1,UNITS)
    assert error < F(1,250)
    layers = []
    faces = {plane:np.empty((n,n,n,n),dtype=np.int32)
             for plane in combinations(range(4),2)}
    total = 0
    counts = {scope:[0]*11 for scope in ('spatial','all')}
    current = layer(0)
    for time in range(n):
        following = layer((time+1)%n)
        temporal = []
        vectors = {}
        for mu in range(3):
            for nu in range(mu+1,4):
                after_mu = following[...,nu,:] if mu==0 else np.roll(current[...,nu,:],-1,axis=mu-1)
                after_nu = np.roll(current[...,mu,:],-1,axis=nu-1)
                forward = multiply(current[...,mu,:],after_mu)
                other = multiply(current[...,nu,:],after_nu)
                if curvature:
                    conjugate = other.copy()
                    conjugate[...,1:] *= -1
                    imag = multiply(forward,conjugate)[...,1:]
                    denominator = SCALE**4//128
                    vec = (imag+denominator//2)//denominator
                    assert (vec*vec).sum(axis=-1).max() <= 130**2
                    vectors[mu,nu] = vec
                # Scalar part of (AB)(DC)^*. Each integer dot product is
                # bounded by (SCALE+2)^4, below the signed int64 limit.
                face = (forward*other).sum(axis=-1) // (SCALE**4//UNITS)
                faces[mu,nu][time] = face
                value = int(face.sum())
                total += value
                if mu==0:
                    temporal.append(value)
        layers.append(temporal)
        if curvature:
            for scope,values in count_curvature(vectors).items():
                counts[scope] = [a+b for a,b in zip(counts[scope],values,strict=True)]
        current = following
    checksum = F(total,6*n**4*UNITS)
    assert abs(checksum-F(plaquette)) < F(1,250)
    # An elementary cube contains a near and a far face in each of its
    # three planes. Price its two cheapest distinct faces, in integer units.
    cube_pair = 2*UNITS
    for time in range(n):
        for axes in combinations(range(4),3):
            six = []
            for shift in axes:
                plane = tuple(axis for axis in axes if axis!=shift)
                near = faces[plane][time]
                far = (faces[plane][(time+1)%n] if shift==0 else
                       np.roll(near,-1,axis=shift-1))
                six.extend((near,far))
            cheapest = np.partition(np.stack(six),1,axis=0)[:2]
            cube_pair = min(cube_pair,int(cheapest.sum(axis=0).min()))
    result = dict(period=n,field_sha256=digest,units=UNITS,
                half_trace_error_per_face='1/250',temporal_layer_floor_sums=layers,
                plaquette_header=plaquette.hex(),all_face_floor_sum=total,
                least_cube_pair_sum=cube_pair)
    if rounds:
        assert 1<=rounds<=256
        result.update(surface_prices(faces,rounds))
    if curvature:
        result['rounded_singular_above_j_over_16'] = counts
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('field',type=Path)
    parser.add_argument('--rounds',type=int,default=0)
    parser.add_argument('--curvature',action='store_true')
    args = parser.parse_args()
    print(json.dumps(measure(args.field,args.rounds,args.curvature)))
