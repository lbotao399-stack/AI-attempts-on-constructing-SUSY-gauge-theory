"""Check artifact bindings, disjoint Gauss shards and exact integral enclosures."""
from fractions import Fraction as Q
import hashlib
import json
from math import comb
from pathlib import Path
import subprocess
import sys

base=Path(__file__).resolve().parent


def check_run(run):
    order,cutoff=run['order'],run['momentum_cutoff']
    total=order*comb(order+2,3)
    rows=run['rows']
    shards=len(rows)
    lower=upper=Q(0)
    count=0
    assert shards > 0 and 5 <= cutoff <= 16
    for index,line in enumerate(rows):
        ident,parts,terms,lo,hi=line.split()
        assert (int(ident),int(parts))==(index,shards)
        expected=4*((total+shards-1-index)//shards)
        assert int(terms)==expected
        a,b=Q(float.fromhex(lo)),Q(float.fromhex(hi))
        assert a<=b
        lower+=a
        upper+=b
        count+=expected
    if 'slurm_rows_sha256' in run:
        groups=run['slurm_rows_sha256']
        assert groups and shards%len(groups)==0
        size=shards//len(groups)
        actual={hashlib.sha256(('\n'.join(rows[start:start+size])+'\n').encode()).hexdigest()
                for start in range(0,shards,size)}
        assert len(set(job for job,_ in groups))==len(groups)
        assert len(actual)==len(groups) and actual=={digest for _,digest in groups}
    assert count==4*total
    error=Q(32*2*10**29,2**(2*order))
    lower-=error
    upper+=error
    print(f'order {order}, cutoff {cutoff}, {count} sector evaluations')
    return lower,upper


def main():
    data=json.loads((base/'limiting_ward_certificate.json').read_text())
    for name,digest in data['sha256'].items():
        assert hashlib.sha256((base/name).read_bytes()).hexdigest()==digest, name
    orders=sorted({run['order'] for run in data['runs']})
    for order in orders:
        raw=subprocess.check_output([sys.executable,'-I','-B',str(base/'gauss_nodes.py'),str(order)])
        assert hashlib.sha256(raw).hexdigest()==data['node_sha256'][str(order)]
    values=[check_run(run) for run in data['runs']]
    lower=max(a for a,b in values)
    upper=min(b for a,b in values)
    lo,hi=map(Q,data['certified_interval'])
    assert 0<lo<lower<=upper<hi
    print('Certified positive integral in ('+', '.join(data['certified_interval'])+').')

if __name__=='__main__':main()
