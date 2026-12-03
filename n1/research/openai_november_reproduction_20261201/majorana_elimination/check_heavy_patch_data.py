"""Replay patch spectra, exact rank enclosures, and optional source-archive checks."""
import argparse
import base64
from collections import Counter
from fractions import Fraction
import hashlib
import io
import json
import lzma
from pathlib import Path
import sys

import numpy as np

base=Path(__file__).resolve().parent
sys.path.insert(0,str(base))
from heavy_patch_spectrum import open_field
from verify_heavy_patch_rank import certify
from verify_heavy_patch_witness import enclose


class CapturedPatch:
    def __init__(self,data):
        n=int(data['period'])
        self.shape=(n,)*4+(4,4)
        self.links={tuple(k):q for k,q in zip(data['keys'],data['archive_links'])}
        assert len(self.links)==432
    def __getitem__(self,key):
        return self.links[key]


def replay(path=None):
    source=None
    if path:
        with path.open('rb') as stream:
            digest=hashlib.file_digest(stream,'sha256').hexdigest()
        source=open_field(path)
    samples=json.loads(lzma.decompress((base/'heavy_patch_samples.json.xz').read_bytes()))
    counts=Counter();ranks=Counter();below=Counter();witnesses=0;matched=0
    for name,packet in sorted(samples.items()):
        header=packet['header'];witness=packet['witness']
        receipt=(header+'\nwitness '+witness+'\n').encode()
        assert hashlib.sha256(receipt).hexdigest()==packet['receipt_sha256']
        d=json.loads(header)
        n=d['period'];rows=d['rows'];pilot=name.endswith('-2')
        assert len(rows)==(2 if pilot else 160)
        assert len({tuple(row['center']) for row in rows})==len(rows)
        if not pilot:
            counts[n]+=len(rows)
            for row in rows:
                assert 0<row['least']<2 and 0<row['below_two']<=row['below_floor']<=972
                below[n]+=row['below_floor']
        with np.load(io.BytesIO(base64.b64decode(witness,validate=True)),allow_pickle=False) as data:
            patch=CapturedPatch(data)
            assert list(data['center'])==rows[0]['center'] and int(data['period'])==n
            if source is not None and digest==d['sha256']:
                for key,q in patch.links.items(): assert source[key].tobytes()==q.tobytes()
                matched+=1
            lo,hi=enclose(data)
            rank=certify(patch,rows[0]['center'])
            assert 0<=lo<=hi<Fraction(2)
            assert 2<=rank['rank_upper']<=24
            if not pilot:
                ranks[n]+=rank['rank_upper']
            witnesses+=1
            print(name,'Rayleigh millionths',lo*10**6//1,-((-hi*10**6)//1),
                  'certified rank at most',rank['rank_upper'])
    assert counts=={36:1280,42:480,48:480} and len(samples)==15
    assert witnesses==15 and (source is None or matched)
    print('Production patches',dict(counts),'floating retained dimensions',dict(below),
          'witness rank upper sums',dict(ranks),'matched archive extracts',matched)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--field',type=Path,help='check the captured links against this full HiRep archive')
    replay(parser.parse_args().field)
