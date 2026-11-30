"""Enclose the joint sea interaction and original Ward rows on two temporal bonds."""
import argparse
import base64
from fractions import Fraction
import lzma
import math
from pathlib import Path
import zlib

from replay_bond import operator_upper, sqrt_upper
from replay_fibers import by_tag, solutions
from replay_orbits import coefficients, exact_bounds
from replay_periods import at_weight


def unpack(raw):
    header, *lines = raw.splitlines()
    word, n, seed, hot, sweep, mass, beta = header.split()
    assert word == 'field' and abs(float(mass)) == 1/2592
    n, seed, hot, sweep = map(int, (n, seed, hot, sweep))
    assert n >= 8 and hot in (0, 1) and sweep >= 0
    assert abs(float(beta)-4*math.log(n)) < 1e-13
    starts = [i for i,s in enumerate(lines) if s.startswith('bond_index ')]
    assert [lines[i] for i in starts] == ['bond_index 0', 'bond_index 1']
    blocks = [by_tag(lines[lo+1:hi]) for lo,hi in zip(starts, starts[1:]+[len(lines)])]
    for i, block in enumerate(blocks):
        (site, *staple), = block['bond']
        assert int(site) == n*(seed % n**3)+n-2-2*i and len(staple)==8
    tags = by_tag(lines[:starts[0]])
    (gap,), = tags['spatial_gap']
    origin = int(tags.get('time_origin', [['0']])[0][0])
    assert 0 <= origin < n
    mass = Fraction(1 if float(mass)>0 else -1, 2592)
    h = Fraction(float.fromhex(gap))+mass
    assert h > 0
    return (n,seed,hot,sweep,origin,mass), h, lines, tags, blocks


def field_bounds(raw):
    key, h, lines, tags, blocks = unpack(raw)
    errors, diagonal, cross = [], [], []
    for block in blocks:
        err = {i:e for i,(e,) in solutions(block['bond_column_error'],12,1).items()}
        errors.append(err)
        diag, = block['bond_local']
        off, = block['bond_other_rows']
        diagonal.append(operator_upper(diag,err))
        cross.append(operator_upper(off,err))
    assert all(2*x<1 for x in diagonal)
    theta = 4*cross[0]*cross[1]/((1-2*diagonal[0])*(1-2*diagonal[1]))
    assert theta < 1
    compressed = []
    for i in range(2):
        for row in range(12):
            for j in range(2):
                matrix, = blocks[j]['bond_local' if i==j else 'bond_other_rows']
                compressed.extend(matrix[24*row:24*(row+1)])
    err = {12*j+k:v for j,group in enumerate(errors) for k,v in group.items()}
    # The 24 rows use distinct input slots. One full residual covers both halves.
    norm = operator_upper(compressed,err,24)
    assert 2*norm<1
    e = sqrt_upper(sum(v*v for v in err.values()))
    src = solutions(tags['cert_residual'],4,1)
    source = []
    for spin in range(4):
        entries = []
        for block in blocks:
            flat, = block['bond_source']
            assert len(flat)==96
            entries.extend(Fraction(float(flat[8*r+2*spin+j])) for r in range(12) for j in (0,1))
        source.append(sqrt_upper(sum(v*v for v in entries))+src[spin][0]/h)
    sinks = [solutions(block['bond_sink_upper'],12,12) for block in blocks]
    row_norm = 12*sqrt_upper(Fraction(key[0]**3))
    bounds = []
    for ch, anchor in enumerate(exact_bounds(lines)):
        radius = 0
        for spin in range(4):
            length = sqrt_upper(sum(col[4*ch+spin]**2 for group in sinks for col in group.values()))
            radius += (length+row_norm*e)*source[spin]
        radius *= 2/(1-2*norm)
        bounds.append(tuple(v+(-radius if i%2==0 else radius) for i,v in enumerate(anchor)))
    return key, theta, norm, bounds


def records(path):
    with lzma.open(path,'rb') as stream:
        for line in stream:
            encoded, crc = line.split()
            raw = zlib.decompress(base64.b64decode(encoded,validate=True))
            assert zlib.crc32(raw)==int(crc)
            yield raw.decode()


def verify(archive):
    groups={}
    for raw in records(archive):
        key, theta, norm, bounds=field_bounds(raw)
        n,seed,hot,sweep,origin,mass=key
        assert n in (36,39) and sweep==8 and seed==16000320+2*(n==39)+hot
        assert origin in (0,n//3) and theta<Fraction(19267,10**6) and 2*norm<Fraction(156,1000)
        group=groups.setdefault((n,origin,mass),{})
        assert hot not in group
        group[hot]=bounds
    assert len(groups)==8 and all(set(group)=={0,1} for group in groups.values())
    floor=Fraction(5,10**14)
    for (n,origin,mass),group in sorted(groups.items()):
        p=coefficients(group[0],group[1],2)
        d=coefficients(group[0],group[1],0)
        if n==39 and origin==0:
            assert all(lo>factor*Fraction(9,10**15) for factor,(lo,_) in zip((1,2,1),p))
        elif n==39:
            assert at_weight(p,3)[1]<0<at_weight(p,10)[0] and at_weight(p,50)[1]<0
            # Every coefficient of the derivative of D(r) - floor*(1+r)^2 is positive.
            assert d[2][0]>floor and d[1][0]>2*floor and at_weight(d,3)[0]>16*floor
        else:
            left,right=(1,2) if origin==0 else (1,3)
            assert p[0][0]>0>p[2][1] and at_weight(p,left)[0]>0>at_weight(p,right)[1]
            if origin==0:
                assert d[2][1]<0
                assert all(at_weight(d,r)[0]>floor*(1+r)**2 for r in (left,right))
            else:
                assert d[2][0]>0
                assert all(at_weight(d,r)[1]<-floor*(1+r)**2 for r in (left,right))
        print(n,origin,mass,'certified joint-fiber sign tests passed')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    verify(parser.parse_args().archive)
