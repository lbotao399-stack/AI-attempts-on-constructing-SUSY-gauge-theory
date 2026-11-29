"""Validate the period-36 root after integration over all fundamental center lifts."""
import argparse
import base64
import lzma
import re
import zlib
from fractions import Fraction as F
from pathlib import Path

from replay_mass_curve import add, average, num_tangent, read_curves, ward


def center_probability(half_trace_pair):
    side=36
    assert half_trace_pair>=F(131,250)
    q=F(24,10**6)
    assert (80/q)**125<side**524
    exponent=F(6*side**4,80)*q**6/(1-q)
    # The empty surface has relative weight 1 and exp(x)-1 <= x/(1-x) on [0,1).
    assert 0<exponent<1
    return exponent/(1-exponent)


def field_identity(path, origins):
    digests=set()
    selected=set()
    with lzma.open(path,'rb') as archive:
        for line in archive:
            packed,checksum=line.split()
            raw=zlib.decompress(base64.b64decode(packed,validate=True))
            assert zlib.crc32(raw)==int(checksum)
            identity,head=raw.splitlines()[:2]
            tag,*fields,gap=head.split()
            assert tag==b'curve'
            n,seed,hot,sweeps,origin=map(int,fields)
            if (n,seed,hot,sweeps)!=(36,16000320,0,8) or origin not in origins:
                continue
            kind,digest=identity.split()
            assert kind==b'untranslated_sha256' and re.fullmatch(b'[0-9a-f]{64}',digest)
            assert F(float.fromhex(gap.decode()))-F(1,2592)>F(1,800)
            digests.add(digest.decode())
            assert origin not in selected
            selected.add(origin)
    assert selected==set(origins) and len(digests)==1
    return digests.pop()


def check(archive,center):
    origins=(1,3,20,22)
    field=field_identity(archive,origins)
    record=center.strip().split()
    assert record[:5]==['center','36','16000320','0','8']
    entries=dict(zip(record[5::2],record[6::2],strict=True))
    assert entries['untranslated_sha256']==field
    probability=center_probability(F(float.fromhex(entries['cube_pair'])))
    curves=read_curves(archive,require_digest=True)
    subset=[curves[36,16000320,0,8,origin] for origin in origins]

    def rows(x,derivative=False,tube=False):
        radius=2*576*800*probability
        if derivative:
            radius*=F(800,2592)
        if tube:
            radius+=F(1,2**40)
        return [add(v,(-radius,radius)) for v in average(subset,x,derivative)]

    left,_=ward(rows((F(-1),F(-1))))
    right,_=ward(rows((F(1),F(1))))
    assert left[1]<-F(77,10**17) and right[0]>F(18,10**17)
    for i in range(32):
        cell=(F(i,16)-1,F(i+1,16)-1)
        vals=rows(cell,tube=True)
        _,den=ward(vals)
        slope=num_tangent(vals,rows(cell,True,tube=True))
        assert den[0]>F(79,10**14)
        assert F(5,10**16)<slope[0]<=slope[1]<F(56,10**17)
    for value,direction in [(F(23,50),-1),(F(33,50),1)]:
        pen,_=ward(rows((value,value),tube=True))
        assert (pen[1]<0 if direction<0 else pen[0]>0)
    intervals=[(-151,-150),(24,25),(-131,-130),(-279,-278)]
    from replay_mass_curve import evaluate
    for curve,(low,high) in zip(subset,intervals,strict=True):
        left,right=evaluate(curve,(F(0),F(0)))[0]
        assert F(low,10**8)<left<=right<F(high,10**8)
        for lo,hi in evaluate(curve,(F(-1),F(1))):
            assert max(abs(lo),abs(hi))+F(1,2**40)<F(1,2**17)
    print('Open projected tubes of chord radius 2^-76 pass the enlarged row and derivative tests.')
    print('All 32 mass cells passed for four translated adjoint exteriors with the entire center fiber.')
    print('7.9e-13 < determinant; 5e-16 < dP/d(2592m) < 5.6e-16; 23/50 < 2592*m_root < 33/50.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('center_record',type=Path)
    args=parser.parse_args()
    check(args.archive,args.center_record.read_text())
