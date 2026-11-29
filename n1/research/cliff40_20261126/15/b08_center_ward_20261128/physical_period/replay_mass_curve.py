"""Rigorous polynomial enclosures on the full bare-mass cap for each signed Ward row."""
import argparse
import base64
from fractions import Fraction as F
import lzma
import math
import re
from pathlib import Path
import zlib

from replay_bond import sqrt_upper
from replay_periods import cross


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def minus(a,b):
    return a[0]-b[1],a[1]-b[0]


def mul_const(a,c):
    return (c*a[0],c*a[1]) if c>=0 else (c*a[1],c*a[0])


def parse_curve(raw):
    header,*lines=raw.decode().splitlines()
    tag,n,seed,hot,sweep,origin,gap=header.split()
    assert tag=='curve'
    key=tuple(map(int,(n,seed,hot,sweep,origin)))
    n=key[0]
    h=F(float.fromhex(gap))-F(1,2592)
    assert h>0
    terms={}
    sinks={}
    for line in lines:
        if line.startswith('mass_sink '):
            _,col,*values=line.split()
            k=int(col)
            assert k not in sinks and 0<=k<4 and len(values)==3
            sinks[k]=tuple(F(float.fromhex(w)) for w in values)
            assert all(v>=0 for v in sinks[k])
            continue
        name,col,j,*words=line.split()
        assert name=='mass_term' and len(words)==8
        k=int(col),int(j)
        assert k not in terms
        row=tuple(F(float.fromhex(w)) for w in words)
        assert row[0]>=0 and row[1]>=0 and all(row[i]<=row[i+1] for i in (2,4,6))
        terms[k]=row
    degree=max(j for col,j in terms)
    assert set(terms)=={(col,j) for col in range(4) for j in range(degree+1)}
    coeff=[]
    for j in range(degree+1):
        projected=[]
        for ch in range(3):
            for gamma in (False,True):
                readout=(F(0),F(0))
                for col in range(4):
                    interval=terms[col,j][2+2*ch:4+2*ch]
                    readout=add(readout,mul_const(interval,-1 if gamma and col>=2 else 1))
                projected.append(readout)
        coeff.append(projected)
    if sinks:
        assert set(sinks)==set(range(4))
    else:
        sinks={col:(12*sqrt_upper(F(n**3)),)*3 for col in range(4)}
    errors=[F(0)]*3
    slopes=[F(0)]*3
    for col in range(4):
        tail=terms[col,degree][1]/2592
        residual=sum(terms[col,j][0] for j in range(degree+1))+tail
        tangent=sum(j*terms[col,j][0] for j in range(1,degree+1))+(degree+1)*tail
        for ch,norm in enumerate(sinks[col]):
            errors[ch]+=norm*residual/h
            slopes[ch]+=norm*(tangent/h+residual/(2592*h*h))
    return key,(coeff,errors,slopes)


def evaluate(curve,t,derivative=False):
    coeff,err,grad_err=curve
    assert -1<=t[0]<=t[1]<=1
    values=[]
    for i in range(6):
        acc=(F(0),F(0))
        for j in range(len(coeff)-1, int(derivative)-1, -1):
            acc=add(cross(t,acc),mul_const(coeff[j][i],j if derivative else 1))
        radius=(grad_err if derivative else err)[i//2]
        values.append(add(acc,(-radius,radius)))
    return values


def read_curves(path, require_digest=False):
    curves={}
    digests={}
    with lzma.open(path,'rb') as f:
        for line in f:
            packed,crc=line.split()
            raw=zlib.decompress(base64.b64decode(packed,validate=True))
            assert zlib.crc32(raw)==int(crc)
            digest=None
            if raw.startswith(b'untranslated_sha256 '):
                identity,raw=raw.split(b'\n',1)
                digest=identity.split()[1]
                assert re.fullmatch(b'[0-9a-f]{64}',digest)
            if require_digest:
                assert digest is not None
            key,curve=parse_curve(raw)
            assert digests.setdefault(key[:-1],digest)==digest
            assert key not in curves
            curves[key]=curve
    assert curves
    return curves


def average(curves,t,derivative=False):
    rows=[evaluate(c,t,derivative) for c in curves]
    return [(sum(x[0] for x in v)/len(rows),sum(x[1] for x in v)/len(rows)) for v in zip(*rows)]


def ward(rows):
    c1,c2,t1,t2,s1,s2=rows
    return minus(cross(s2,t1),cross(s1,t2)),minus(cross(c1,t2),cross(c2,t1))


def num_tangent(rows,d):
    _,_,t1,t2,s1,s2=rows
    _,_,dt1,dt2,ds1,ds2=d
    return minus(add(cross(ds2,t1),cross(s2,dt1)),add(cross(ds1,t2),cross(s1,dt2)))


def check_crossing(curves):
    f=[curves[36,16000320,0,8,origin] for origin in (1,3,20,22)]
    minus_p,minus_d=ward(average(f,(F(-1),F(-1))))
    plus_p,plus_d=ward(average(f,(F(1),F(1))))
    print('curve endpoint numerator bounds',tuple(map(float,minus_p)),tuple(map(float,plus_p)))
    ranges=[]
    for i in range(32):
        cell=(F(i,16)-1,F(i+1,16)-1)
        rows=average(f,cell)
        P,D=ward(rows)
        ranges.append((D,num_tangent(rows,average(f,cell,True))))
    dlo=min(d[0] for d,t in ranges)
    tlo=min(t[0] for d,t in ranges);thi=max(t[1] for d,t in ranges)
    print('uniform denominator lower, scaled numerator derivative interval',float(dlo),float(tlo),float(thi))
    assert dlo>F(7,10**13)
    return dlo,tlo,thi


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('--crossing',action='store_true')
    args=parser.parse_args()
    curves=read_curves(args.archive)
    print('Full-cap polynomial fields:',len(curves))
    if args.crossing:check_crossing(curves)
