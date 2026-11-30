"""Restore the signed Majorana change and integrate an unmarked temporal bond."""
import argparse
from functools import lru_cache
import json
import math
from pathlib import Path
import numpy as np
from scipy.special import ive


def quaternion_product(a,b):
    return np.concatenate((a[...,:1]*b[...,:1]-(a[...,1:]*b[...,1:]).sum(axis=-1,keepdims=True),
                           a[...,:1]*b[...,1:]+b[...,:1]*a[...,1:]+np.cross(a[...,1:],b[...,1:])),axis=-1)


def rotation(q):
    w=q[...,0]
    v=q[...,1:]
    r=2*v[...,None]*v[...,None,:]+(2*w*w-1)[...,None,None]*np.eye(3)
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        r[...,i,j]-=2*w*v[...,k]
        r[...,j,i]+=2*w*v[...,k]
    return r


def pair_coefficients(matrix):
    """Normalized Pfaffian along the affine bond update, in increasing degree."""
    powers=matrix.copy()
    traces=[]
    coefficients=[np.ones(len(matrix),dtype=complex)]
    for k in range(1,5):
        traces.append(np.trace(powers,axis1=-2,axis2=-1))
        coefficients.append(sum((-1)**j*tr*coefficients[k-1-j] for j,tr in enumerate(traces))/(2*k))
        if k<4:
            powers=powers@matrix
    return coefficients


def bond_update(old,q):
    delta=rotation(q)-rotation(old)
    update=np.zeros((len(q),12,12))
    for spin in range(4):
        positions=slice(3*spin,3*spin+3)
        update[:,positions,positions]=-delta.transpose(0,2,1) if spin<2 else -delta
    return update


def evaluate(record,q):
    update=bond_update(record['old'],q)
    matrix=update@record['local']
    coefficients=pair_coefficients(matrix)
    weight=sum(coefficients)
    product=update@record['source']
    correction=product.copy()*0
    for k in range(4):
        correction+=sum(coefficients[:4-k])[:,None,None]*product
        if k<3:
            product=-(matrix@product)
    responses=np.einsum('caj,nja->nca',record['sink'],correction)
    traces=np.stack((responses.sum(axis=2),responses[...,:2].sum(axis=2)-responses[...,2:].sum(axis=2)),axis=-1)
    return weight,weight[:,None,None]*record['rows']-traces


@lru_cache(maxsize=4)
def sphere_rule(radial_order,degree=8):
    if degree not in (4,8) or radial_order<=degree:
        raise ValueError("The radial rule must cover the polynomial degree")
    azimuth=10 if degree==8 else 5
    vertical,weights=np.polynomial.legendre.leggauss(degree//2+1)
    angles=np.arange(azimuth)*2*np.pi/azimuth
    z,angle=np.meshgrid(vertical,angles,indexing='ij')
    transverse=np.sqrt(1-z*z)
    axes=np.stack([transverse*np.cos(angle),transverse*np.sin(angle),z],axis=-1).reshape(-1,3)
    axial_weights=np.repeat(weights/(2*azimuth),azimuth)
    theta=np.pi*np.arange(1,radial_order+1)/(radial_order+1)
    w=np.cos(theta)
    quats=np.concatenate((np.broadcast_to(w[:,None,None],(len(w),len(axes),1)),
                          np.sin(theta)[:,None,None]*axes[None,:,:]),axis=2)
    levels=np.arange(1,degree+2)
    characters=np.sin(theta[:,None]*levels)/np.sin(theta)[:,None]
    basis=2*np.sin(theta)[:,None]**2*characters/(radial_order+1)
    return quats.reshape(-1,4),basis,axial_weights


def cubature(record,radial_order=9,degree=8):
    z=record['beta']*np.linalg.norm(record['staple'])
    mean=record['staple']/np.linalg.norm(record['staple']) if z else np.array([1.,0,0,0])
    quats,basis,axial_weights=sphere_rule(radial_order,degree)
    characters=np.zeros(degree+1)
    if z:
        levels=np.arange(1,degree+2)
        characters=levels*ive(levels,z)/ive(1,z)
    else:
        characters[0]=1
    weights=np.outer(basis@characters,axial_weights).ravel()
    return quaternion_product(quats,mean),weights


def integrate(record,radial_order=9):
    quats,weights=cubature(record,radial_order)
    pf,marks=evaluate(record,quats)
    assert abs(weights.sum()-1)<5e-12
    avg=weights@pf
    rows=np.tensordot(weights,marks,axes=1)
    assert np.max(abs(rows.imag))<1e-7 and abs(avg.imag)<1e-7
    if record['m']>0 and (pf.real.min()<=0 or avg.real<=0):
        raise ArithmeticError('Positive endpoint conditional Pfaffian test failed')
    return avg.real,rows.real,float(pf.real.min()),float(pf.real.max())


def complex_matrix(values,shape):
    data=np.array(values,dtype=float).reshape(*shape,2)
    return data[...,0]+1j*data[...,1]


def read_records(lines):
    record=None
    for line in lines:
        v=line.split()
        if not v:continue
        tag=v[0]
        if tag=='field':
            if record is not None:yield record
            n,seed,hot,sweep=map(int,v[1:5])
            record=dict(n=n,seed=seed,hot=hot,sweep=sweep,m=float(v[5]),beta=float(v[6]),
                        rows=[],sink=[],residuals=[],bond_residuals=[],cert=[])
        elif tag=='spatial_gap':
            record['gap_hex']=v[1]
        elif tag=='bond':
            record['site']=int(v[1]);record['old']=np.array(v[2:6],float);record['staple']=np.array(v[6:10],float)
        elif tag in ('bond_source','bond_local','bond_sink'):
            shape={'bond_source':(12,4),'bond_local':(12,12),'bond_sink':(4,12)}[tag]
            a=complex_matrix(v[1:],shape)
            if tag=='bond_sink':record['sink'].append(a)
            else:record[tag[5:]]=a
        elif tag=='row':
            record['rows'].append(np.array(v[3:5],float)+1j*np.array(v[5:7],float))
        elif tag=='solve': record['residuals'].append(float(v[4]))
        elif tag=='bond_solve': record['bond_residuals'].append(float(v[3]))
        elif tag=='cert_row':record['cert'].append([float.fromhex(w) for w in v[2:]])
    if record is not None:yield record


def summarize(record):
    record['rows']=np.array(record['rows'])
    assert record['rows'].shape==(3,2) and len(record['residuals'])==4 and len(record['bond_residuals'])==12
    assert np.array(record['sink']).shape==(3,4,12)
    pf,marks=evaluate(record,record['old'][None,:])
    np.testing.assert_allclose(pf,1,rtol=0,atol=1e-13)
    np.testing.assert_allclose(marks[0],record['rows'],rtol=0,atol=1e-13)
    avg,rows,small,large=integrate(record)
    result={k:record[k] for k in ('n','seed','hot','sweep','m','beta','site','cert')}
    result.update(rows=record['rows'].real.tolist(),conditional_pf_ratio=float(avg),
                  conditional_cofactors=rows.tolist(),node_pf_range=[small,large],
                  max_source_residual=max(record['residuals']),max_bond_residual=max(record['bond_residuals']))
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    with args.output.open() as stream:
        for record in read_records(stream):print(json.dumps(summarize(record),allow_nan=False))
