"""Enclose every replacement of the certified temporal bond in each Ward history."""
import argparse
import base64
from collections import defaultdict
from fractions import Fraction
import lzma
import math
from pathlib import Path
import zlib

from replay_bond import operator_upper, sqrt_upper
from replay_orbits import coefficients, exact_bounds
from replay_periods import at_weight, determinant


def by_tag(rows):
    tags=defaultdict(list)
    for row in rows:
        name,*v=row.split()
        tags[name].append(v)
    return tags


def solutions(rows,count,entries):
    result={}
    for index,*values in rows:
        i=int(index)
        assert i not in result and len(values)==entries
        result[i]=tuple(Fraction(float.fromhex(x)) for x in values)
    assert set(result)==set(range(count))
    return result


def enlarge(body):
    header,*rows=body.splitlines()
    n,seed,hot,sweep=map(int,header.split()[:4])
    mass=Fraction(1 if float(header.split()[4])>0 else -1,2592)
    assert float(mass)==float(header.split()[4])
    tags=by_tag(rows)
    (gap,),=tags['spatial_gap']
    h=Fraction(float.fromhex(gap))+mass
    assert h>Fraction(1,800)
    (origin,),=tags['time_origin']
    origin=int(origin)
    assert 0<=origin<n
    bond,=tags['bond']
    assert int(bond[0])==n*(seed%n**3)+n-2 and n>=9
    errors={k:v[0] for k,v in solutions(tags['bond_column_error'],12,1).items()}
    local,=tags['bond_local']
    local_bound=operator_upper(local,errors)
    assert 2*local_bound<1
    # Compressed source columns: exact centre values are stored dyadics.
    source,=tags['bond_source']
    source=[Fraction(float(x)) for x in source]
    assert len(source)==96
    src_res=solutions(tags['cert_residual'],4,1)
    src=[]
    for spin in range(4):
        coords=[source[8*i+2*spin+j] for i in range(12) for j in (0,1)]
        src.append(sqrt_upper(sum(x*x for x in coords))+src_res[spin][0]/h)
    sink=solutions(tags['bond_sink_upper'],12,12)
    errors_norm=sqrt_upper(sum(e*e for e in errors.values()))
    # Each unit clover-plane quaternion vector has length <=2; six planes,
    # unitary Clifford products, every site. Centered shifts cost total weight one.
    row_norm=12*sqrt_upper(Fraction(n**3))
    fixed=exact_bounds(rows)
    fiber=[]
    for ch in range(3):
        error=Fraction(0)
        for spin in range(4):
            readout=sqrt_upper(sum(sink[i][4*ch+spin]**2 for i in range(12)))+row_norm*errors_norm
            error+=readout*src[spin]
        error*=2/(1-2*local_bound)
        # Permit all remaining fundamental links to move simultaneously.
        eta=Fraction(1,2**75)
        radius=4*eta*(576/(h-8*eta)+1152/(h*(h-8*eta))+576/h)
        assert radius < Fraction(1,10**12)
        error+=radius
        fiber.append(tuple(x+(-error if j%2==0 else error) for j,x in enumerate(fixed[ch])))
    return (n,seed,hot,sweep,origin,mass),fiber,local_bound


def read_pairs(path):
    groups=defaultdict(dict)
    with lzma.open(path,'rb') as f:
        for line in f:
            packed,crc=line.split()
            raw=zlib.decompress(base64.b64decode(packed,validate=True))
            assert zlib.crc32(raw)==int(crc)
            pair=[]
            for body in raw.decode().split('field ')[1:]:
                key,rows,local=enlarge(body)
                n,seed,hot,sweep,origin,mass=key
                assert sweep==8 and seed==16000320+2*(n==39)+hot and n in (36,39)
                g=groups[n,origin,mass]
                assert hot not in g
                g[hot]=rows
                pair.append(key)
            assert len(pair)==2 and pair[0][:-1]==pair[1][:-1] and pair[0][-1]==-pair[1][-1]
    return groups


def main(path):
    groups=read_pairs(path)
    for (n,origin,mass),group in sorted(groups.items()):
        assert set(group)=={0,1}
        cold,hot=group[0],group[1]
        for ch,name in ((0,'den'),(2,'num')):
            poly=coefficients(cold,hot,ch)
            print(n,origin,mass,name,'1e-18 units',[(math.floor(a*10**18),math.ceil(b*10**18)) for a,b in poly])
        if n==39 and origin==0:
            margin=Fraction(5,10**15)
            offset=Fraction(45,10**14)
            for i,j,bound in [(0,0,margin),(0,1,margin-offset),(1,0,margin+2*offset),(1,1,margin)]:
                signed=determinant(group[i][2],group[j][1])
                assert -signed[1]>bound
        if n==36 and origin==0:
            P=coefficients(cold,hot,2)
            D=coefficients(cold,hot,0)
            assert P[0][0]>0>P[2][1]
            left,right=Fraction(6,5),Fraction(8,5)
            assert at_weight(P,left)[0]>0>at_weight(P,right)[1]
            assert D[2][1]<0
            for weight in (left,right):
                assert at_weight(D,weight)[0]>Fraction(6,10**14)*(1+weight)**2
    return groups


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    main(parser.parse_args().archive)
