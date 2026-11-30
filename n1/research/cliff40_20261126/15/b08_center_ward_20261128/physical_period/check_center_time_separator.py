"""Exact signed-center transfer on a 2 by 1 by 1 spatial torus and four times."""
from fractions import Fraction
from itertools import combinations
from math import prod
from random import Random

import numpy as np


SITES = 2
TIMES = 4
SPATIAL = range(3)
RAW = range(1 << (3*SITES))
WINDS = range(8)
PAIRS = list(combinations(SPATIAL, 2))
# Signed integer encodings of 1,i,j,k in the quaternion group.
TABLE = ((1,2,3,4),(2,-1,4,-3),(3,-4,-1,2),(4,3,-2,-1))


def multiply(a,b):
    return (1 if a*b>0 else -1)*TABLE[abs(a)-1][abs(b)-1]


def inverse(a):
    return a if abs(a)==1 else -a


def neighbor(x,i):
    return 1-x if i==0 else x


def site_bit(state,x,i):
    return (state >> (3*x+i)) & 1


def face_bit(state,x,i,j):
    return (site_bit(state,x,i) ^ site_bit(state,neighbor(x,i),j)
            ^ site_bit(state,neighbor(x,j),i) ^ site_bit(state,x,j))


def slice_label(state):
    flux = tuple(face_bit(state,x,i,j) for x in range(SITES) for i,j in PAIRS)
    wind = (site_bit(state,0,0)^site_bit(state,1,0)) + 2*site_bit(state,0,1) + 4*site_bit(state,0,2)
    return flux,wind


def base_faces():
    rng=Random(149)
    links = {(t,x,i):rng.choice((-4,-3,-2,-1,1,2,3,4))
             for t in range(TIMES) for x in range(SITES) for i in range(4)}
    faces = {}
    for t,x,i in links:
        for j in range(i+1,4):
            second=links[t,neighbor(x,i),j]
            opposite=links[(t+int(j==3))%TIMES,neighbor(x,j),i]
            faces[t,x,i,j]=multiply(multiply(links[t,x,i],second),
                                     multiply(inverse(opposite),inverse(links[t,x,j])))
    return faces


def plaquette_price(face,bit):
    # exp(beta*z*Re(q)) divided by a face-dependent constant, beta=log(2)/2.
    return 2 if face*(-1)**bit==1 else 1


def kernels(t,faces):
    matrices = [np.zeros((len(RAW),len(RAW)),dtype=object) for _ in range(2)]
    probes = [(x,i) for x in range(SITES) for i in SPATIAL if abs(faces[t,x,i,3])>1]
    x_probe,i_probe = probes[0] if probes else (0,0)
    for state in RAW:
        spatial_weight=1
        for x in range(SITES):
            for i,j in PAIRS:
                spatial_weight*=plaquette_price(faces[t,x,i,j],face_bit(state,x,i,j))
        for following in RAW:
            for temporal in range(1 << SITES):
                weight=spatial_weight
                marked=0
                for x in range(SITES):
                    for i in SPATIAL:
                        bit=(site_bit(state,x,i)^site_bit(following,x,i)
                             ^((temporal>>x)&1)^((temporal>>neighbor(x,i))&1))
                        q=faces[t,x,i,3]
                        weight*=plaquette_price(q,bit)
                        if (x,i)==(x_probe,i_probe):
                            marked=(1 if q>0 else -1)*(-1)**bit
                matrices[0][state,following]+=weight
                matrices[1][state,following]+=marked*weight
    return matrices


def contraction(r):
    # The x seam has one bond; the y and z seams have two each.
    return prod(Fraction(2**area-1,2**area+1) for i,area in enumerate((1,2,2)) if (r>>i)&1)

def main():
    faces=base_faces()
    labels=list(map(slice_label,RAW))
    fluxes=sorted({b for b,_ in labels})
    assert len(fluxes)==2**(2*SITES-2)
    assert set(labels)=={(b,h) for b in fluxes for h in WINDS}
    assert all(labels.count(entry)==2**(SITES-1) for entry in set(labels))
    layers=[kernels(t,faces) for t in range(TIMES)]

    # Check every pair of raw boundary states before taking any traces.
    transformed=[]
    for layer in layers:
        layer_modes=[]
        for insertion,raw in enumerate(layer):
            table={}
            for i,(b,h) in enumerate(labels):
                for j,(c,k) in enumerate(labels):
                    key=b,c,h^k
                    assert table.setdefault(key,raw[i,j])==raw[i,j]
            modes=[]
            for r in WINDS:
                modes.append(np.array([[sum((-1)**((r&h).bit_count())*table[b,c,h]
                                            for h in WINDS) for c in fluxes] for b in fluxes],dtype=object))
            if insertion==0:
                for r in WINDS:
                    c=contraction(r)
                    assert np.all(np.abs(modes[r])*c.denominator <= c.numerator*modes[0])
            layer_modes.append(modes)
        transformed.append(layer_modes)

    # Every choice of zero, one, or more marked time layers.
    for mask in range(1 << TIMES):
        marks=[(mask>>t)&1 for t in range(TIMES)]
        raw=np.eye(len(RAW),dtype=object)
        for t,mark in enumerate(marks):
            raw=raw@layers[t][mark]
        modes_total=0
        for r in WINDS:
            small=np.eye(len(fluxes),dtype=object)
            for t,mark in enumerate(marks):
                small=small@transformed[t][mark][r]
            modes_total+=np.trace(small)
        assert np.trace(raw)==2**((SITES-1)*TIMES)*modes_total
    # A flat SO(3) field with anticommuting SU(2) lifts: i across the
    # spatial x seam and j across the temporal seam. Only their corner
    # plaquette has negative half-trace. Exact Fourier components at this
    # single adjoint field need not be nonnegative.
    reps={label:i for i,label in enumerate(labels)}
    def vacuum_sectors(twisted):
        sheets = {key:(-1 if twisted and key==(TIMES-1,1,0,3) else 1)
                  for key in faces}
        ordinary = kernels(0,sheets)[0]
        final = kernels(TIMES-1,sheets)[0]
        result=[]
        for r in WINDS:
            product=np.eye(len(fluxes),dtype=object)
            for matrix in [ordinary]*(TIMES-1)+[final]:
                piece=np.array([[sum((-1)**((r&h).bit_count())*matrix[reps[b,0],reps[c,h]]
                                     for h in WINDS) for c in fluxes] for b in fluxes],dtype=object)
                product=product@piece
            result.append(int(np.trace(product)))
        return result
    positive=vacuum_sectors(False)
    frustrated=vacuum_sectors(True)
    assert all(value>0 for value in positive)
    for r,value in enumerate(positive):
        assert value<=contraction(r)**TIMES*positive[0]
    assert frustrated==[(-1)**(r&1)*value for r,value in enumerate(positive)]
    print('Integer center-sector sums at the twisted flat adjoint field:', frustrated)
    # Both complementary strips read the same relative winding on every path;
    # dropping any one winding bit leaves both signs with positive weight.
    for axis in SPATIAL:
        locations = (0,1) if axis==0 else (0,)
        for s in RAW:
            for u in RAW:
                for v in range(1<<SITES):
                    strip=sum(site_bit(s,x,axis)^site_bit(u,x,axis)
                              ^((v>>x)&1)^((v>>neighbor(x,axis))&1) for x in locations)%2
                    assert strip==(((labels[s][1]^labels[u][1])>>axis)&1)
    # A nonzero conditional correlation of identical strip marks after coarsening.
    first=layers[0][0]@layers[1][0]
    other=layers[2][0]@layers[3][0]
    for axis in SPATIAL:
        weights=[0,0]
        for i,(b,h) in enumerate(labels):
            for j,(c,k) in enumerate(labels):
                if b==c==fluxes[0] and ((h^k)&~(1<<axis))==0:
                    weights[((h^k)>>axis)&1]+=first[i,j]*other[j,i]
        assert all(w>0 for w in weights)
    print('All 32768 raw transfer entries, 16 marked sector traces, and 3 indispensable winding signs passed.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable all exact certificate assertions')
    main()
