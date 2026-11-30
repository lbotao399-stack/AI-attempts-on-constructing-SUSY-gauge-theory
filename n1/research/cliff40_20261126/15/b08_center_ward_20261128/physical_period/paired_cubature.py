"""Evaluate the signed two-link Wilson conditional at a spatially certified exterior."""
import argparse
import numpy as np

from conditional import bond_update, complex_matrix, cubature, evaluate
from paired_fibers import records, unpack


def data(raw):
    key,h,lines,tags,blocks=unpack(raw)
    rows=[line.split() for line in lines if line.startswith('row ')]
    assert [int(r[2]) for r in rows]==[0,1,2]
    traces=np.array([np.array(r[3:5],float)+1j*np.array(r[5:7],float) for r in rows])
    bonds=[]
    for block in blocks:
        bond,=block['bond']
        local,=block['bond_local']
        other,=block['bond_other_rows']
        source,=block['bond_source']
        bonds.append(dict(old=np.array(bond[1:5],float),staple=np.array(bond[5:],float),
                          local=complex_matrix(local,(12,12)),other=complex_matrix(other,(12,12)),
                          source=complex_matrix(source,(12,4)),rows=traces,
                          sink=np.stack([complex_matrix(v,(4,12)) for v in block['bond_sink']]),
                          beta=4*np.log(key[0])))
    return bonds


def conditioned(first,second,q):
    weight,marks=evaluate(first,q[None,:])
    assert abs(weight[0].imag)<1e-12 and weight[0].real>0
    update=bond_update(first['old'],q[None,:])[0]
    resolvent=np.linalg.solve(np.eye(12)+update@first['local'],update)
    after=dict(second,rows=marks[0]/weight[0],
               local=second['local']-first['other']@resolvent@second['other'],
               source=second['source']-first['other']@resolvent@first['source'],
               sink=second['sink']-first['sink']@resolvent@second['other'])
    return weight[0],after


def integrate_pair(first,second):
    q1,w1=cubature(first,5,4)
    q2,w2=cubature(second,5,4)
    weight=0j
    marks=np.zeros((3,2),complex)
    for q,w in zip(q1,w1):
        old,after=conditioned(first,second,q)
        ratios,terms=evaluate(after,q2)
        weight+=w*old*(w2@ratios)
        marks+=w*old*np.tensordot(w2,terms,axes=1)
    assert abs(weight.imag)<1e-11 and weight.real>0 and np.max(np.abs(marks.imag))<1e-11
    return weight.real,marks.real


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive')
    for raw in records(parser.parse_args().archive):
        a,b=data(raw)
        weight,marks=integrate_pair(a,b)
        reverse,reverse_marks=integrate_pair(b,a)
        np.testing.assert_allclose(weight,reverse,rtol=0,atol=2e-12)
        np.testing.assert_allclose(marks,reverse_marks,rtol=0,atol=2e-12)
        singles=[cubature(bond,5,4) for bond in (a,b)]
        product=np.prod([w@evaluate(bond,q)[0] for bond,(q,w) in zip((a,b),singles)]).real
        print(*unpack(raw)[0], 'joint',weight,'single product',product,'difference',weight-product)
