"""Check archived field identity, disjoint supports, integer rank margins and mode counts."""
import base64
from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
from itertools import product
import json
import lzma
from pathlib import Path
import struct
import zlib

base = Path(__file__).resolve().parent


def read_runs(group):
    for name,(digest,receipt) in sorted(group.items()):
        assert hashlib.sha256(receipt.encode()).hexdigest()==digest
        yield name,receipt.splitlines()


def upper(row):
    nu, de = (Fraction.from_float(float.fromhex(row[k])) for k in ('numerator_upper','denominator_lower'))
    assert nu >= 0 and de > 0
    return nu/de


def check():
    packet=json.loads(lzma.decompress((base/'heavy_field_spectra.json.xz').read_bytes()))
    samples=json.loads(lzma.decompress((base/'heavy_patch_samples.json.xz').read_bytes()))
    fields={}
    for name,run in samples.items():
        if name.endswith('-160'):
            n,chain,_=map(int,name.split('-')[-3:])
            fields[n,chain]=json.loads(run['header'])['sha256']
    assert len(fields)==14
    rank_counts=Counter()
    centers=set()
    for name,lines in read_runs(packet['fullrank']):
        n,chain,nshards,shard=map(int,name.split('-')[-4:])
        row=json.loads(lines[-1])
        assert (n,chain,nshards)==(36,0,16) and 0<=shard<nshards
        assert row['sha256']==fields[n,chain] and row['period']==n
        assert row['nshards']==nshards and row['shard']==shard and row['pilot'] is False
        ids=range(shard,(n//2)**4,nshards)
        assert row['count']==len(ids)
        rec=zlib.decompress(base64.b64decode(row['records'],validate=True))
        assert hashlib.sha256(rec).hexdigest()==row['records_sha256'] and len(rec)==10*len(ids)
        for i,(k,lower) in zip(ids,struct.iter_unpack('>Hq',rec)):
            assert i not in centers and 0<=k<=972
            assert k==972 or 16*lower>33*(2**40)+16*170*2**21
            centers.add(i)
            rank_counts[k]+=1
    assert centers==set(range(18**4))
    print('Rank histogram',dict(sorted(rank_counts.items())),'upper sum',sum(k*v for k,v in rank_counts.items()))

    thresholds=(8,32,64,256)
    total=0
    best=defaultdict(lambda:[0]*len(thresholds))
    for name,lines in read_runs(packet['dec03-pack']):
        n,chain,ell,steps=map(int,name.split('-')[-4:])
        assert n in (36,42,48) and steps==180
        axis=range(ell,n-ell+1,2*ell)
        expected=list(product(axis,repeat=4))
        assert len(expected)==len(lines)
        counts=[0]*len(thresholds)
        for i,(center,line) in enumerate(zip(expected,lines)):
            r=json.loads(line)
            assert (r['period'],r['ell'],r['steps'])==(n,ell,steps)
            assert r['trial_seed']==200753+256*(n+chain)+(200000 if n==42 else 0)+i
            assert tuple(r['center'])==center and r['field_sha256']==fields[n,chain]
            q=upper(r)
            for j,den in enumerate(thresholds):
                counts[j]+=2*int(den*q<1)
        best[n,chain]=list(map(max,best[n,chain],counts))
        total+=len(lines)
        print('Packed',n,chain,ell,len(lines),counts)
    assert set(best)==set(fields) and len(packet['dec03-pack'])==20
    targets=Counter()
    for name,lines in read_runs(packet['dec03-heavy-trial']):
        n,chain,ordinal,ell,steps,mode=map(int,name.split('-')[-6:])
        assert len(lines)==1
        r=json.loads(lines[0])
        assert (r['period'],r['ell'],r['steps'],r['physical'])==(n,ell,steps,mode)
        assert r['field_sha256']==fields[n,chain]
        if ell==12:
            targets[n,chain,ordinal]+=1
            print('Single',n,chain,ordinal,mode,'upper millionths',-((-upper(r)*10**6)//1))
    assert len(targets)==7 and set(targets.values())=={2}
    print('Total packed trials',total,'on fields',len(fields))
    for key in sorted(best):
        print('Largest separate packing bounds',*key,best[key])


if __name__=='__main__':
    check()
