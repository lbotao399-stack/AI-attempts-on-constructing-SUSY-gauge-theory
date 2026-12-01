"""Exact periodic/AP Majorana source coefficients versus Fock insertions.

This tests algebra on fixed backgrounds, not a sampled gauge integral.
The all-source bound and physical holonomy integral are proved in the note.
"""
import json
from pathlib import Path
import sys

try:
    import verify_all_slabs as base
except ModuleNotFoundError:
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"continuum_20261124"))
    import verify_all_slabs as base

import sympy as s
from sympy.polys.domains import QQ_I
from sympy.polys.matrices import DomainMatrix


def second_quantization(matrix):
    q=matrix.rows
    subsets=[[i for i in range(q) if mask&(1<<i)] for mask in range(1<<q)]
    out=s.zeros(1<<q)
    for row,ii in enumerate(subsets):
        for col,jj in enumerate(subsets):
            if len(ii)!=len(jj):
                continue
            if not ii:
                out[row,col]=1
            else:
                out[row,col]=QQ_I.to_sympy(DomainMatrix.from_Matrix(
                    matrix.extract(ii,jj)).convert_to(QQ_I).det())
    return out


def closed_majorana(rows,k,boundary_sign,holonomy):
    """boundary_sign=-1 is antiperiodic; +1 is periodic."""
    matrix=s.Matrix(base.majorana(rows,k))
    n=len(rows)
    charge=s.kronecker_product(base.C,s.eye(3))
    forward=-k*boundary_sign*s.kronecker_product(s.eye(4)-base.G0,holonomy)
    backward=-k*boundary_sign*s.kronecker_product(s.eye(4)+base.G0,holonomy.T)
    matrix[12*(n-1):12*n,0:12] += charge*forward
    matrix[0:12,12*(n-1):12*n] += charge*backward
    assert matrix == -matrix.T
    return matrix


def majorana_source_coefficient(matrix,sources,n_time):
    """Direct complementary Pfaffian; no inverse and no division by Pfaffian."""
    indices=[]
    sign=s.Integer((-1)**n_time)  # physical coherent Berezin orientation
    for time,kind,index in sources:
        if kind=="psi":
            indices.append(12*time+6+index)
        elif kind=="bar":
            color=index%3
            if index<3:
                indices.append(12*time+3+color)
                sign=-sign
            else:
                indices.append(12*time+color)
        else:
            raise ValueError(kind)
    if len(indices)%2 or len(indices)!=len(set(indices)):
        return s.S.Zero
    inversions=sum(a>b for j,a in enumerate(indices) for b in indices[j+1:])
    sign*=(-1)**(inversions+sum(indices))
    complement=[j for j in range(matrix.rows) if j not in set(indices)]
    return sign*base.pfaffian(matrix.extract(complement,complement))


def source_operator(density,source_list,ops):
    """All psi factors precede all bar factors; kappa=1/8, sqrt(2k)=1/2."""
    seen_bar=False
    left=s.eye(64)
    right=s.eye(64)
    for kind,index in source_list:
        if kind=="psi":
            assert not seen_bar
            left=base.mul(left,ops[index])
        else:
            seen_bar=True
            right=base.mul(right,ops[index].H)
    return 2**len(source_list)*base.mul(base.mul(left,density),right)


def main():
    k=s.Rational(1,8)
    rows=[
        [base.rotation(4,1,0,0),base.rotation(5,0,1,0),s.eye(3)],
        [base.rotation(5,1,0,0),base.rotation(7,0,1,0),s.eye(3)],
    ]
    densities=[base.fock_density(row,k)[0] for row in rows]
    ops=base.annihilators(6)
    # Independent full-Fock conjugation check of the 12-dimensional Nambu formula.
    b,a=base.slice_data(rows[0],k)
    pairing=a/(2*k)
    one_particle=2*k*b.inv()
    shear=s.BlockMatrix([[s.eye(6),s.zeros(6)],[pairing,s.eye(6)]]).as_explicit()
    diagonal=s.diag(one_particle.inv(),one_particle.T)
    nambu=s.simplify(shear.H*diagonal*shear)
    assert nambu==nambu.H
    doubled=ops+[op.H for op in ops]
    for i in range(12):
        linear=s.zeros(64)
        for j in range(12):
            linear+=nambu[i,j]*doubled[j]
        assert base.mul(densities[0],doubled[i])==base.mul(linear,densities[0])
    # At kappa=1/8 the theorem bounds both Nambu spectral extremes by 112.
    bound=s.Integer(112)
    spectral_checks=[]
    for matrix in (nambu-s.eye(12)/bound,bound*s.eye(12)-nambu):
        minors=[]
        for size in range(1,13):
            value=QQ_I.to_sympy(DomainMatrix.from_Matrix(matrix[:size,:size]).convert_to(QQ_I).det())
            assert value.is_Rational and value>0
            minors.append(str(value))
        spectral_checks.append(minors)
    parity=s.diag(*[(-1)**bin(mask).count("1") for mask in range(64)])
    holonomy=base.rotation(4,0,0,1)
    gauge_fock=second_quantization(s.kronecker_product(s.eye(2),holonomy))
    assert base.mul(gauge_fock.H,gauge_fock)==s.eye(64)
    results=[]
    for word in ((0,),(0,1),(0,1,0)):
        queries=[[],[(0,"psi",0),(0,"bar",0)],[(0,"bar",2)]]
        if len(word)>1:
            queries.extend([
                [(0,"psi",0),(1,"bar",0)],
                [(0,"bar",1),(1,"psi",1)],
                [(0,"psi",0),(0,"psi",2),(1,"bar",0),(1,"bar",2)],
            ])
        for boundary_sign in (-1,1):
            matrix=closed_majorana([rows[i] for i in word],k,boundary_sign,holonomy)
            for sources in queries:
                product=s.eye(64)
                for time,i in enumerate(word):
                    local=[(kind,index) for t,kind,index in sources if t==time]
                    product=base.mul(product,source_operator(densities[i],local,ops))
                product=base.mul(gauge_fock,product)
                if boundary_sign==1:
                    product=base.mul(parity,product)
                fock_value=s.trace(product)
                pf_value=majorana_source_coefficient(matrix,sources,len(word))
                assert s.expand(fock_value-pf_value)==0,(word,boundary_sign,sources,pf_value,fock_value)
                results.append({"word":list(word),"boundary":"antiperiodic" if boundary_sign==-1 else "periodic",
                                "sources":sources,"full_minor_value":str(pf_value),
                                "Fock_value":str(fock_value)})

    # A periodic zero-mode background: vacuum Pfaffian zero, saturated source nonzero.
    identity_rows=[[s.eye(3)]*3]*2
    matrix=closed_majorana(identity_rows,k,1,s.eye(3))
    vacuum=majorana_source_coefficient(matrix,[],2)
    assert vacuum==0
    sources=[(0,"psi",i) for i in range(6)]+[(0,"bar",i) for i in range(6)]
    direct=majorana_source_coefficient(matrix,sources,2)
    density=base.fock_density(identity_rows[0],k)[0]
    local=source_operator(density,[(kind,index) for _,kind,index in sources],ops)
    replay=s.trace(base.mul(parity,base.mul(local,density)))
    assert direct==replay==-s.Rational(1,4096)
    print(json.dumps({"scope":"Exact fixed-background source identities, including holonomy and both time closures.",
                      "kappa":str(k),"source_checks":results,
                      "Nambu_conjugation_checks":12,
                      "Nambu_spectral_interval":["1/112","112"],
                      "positive_principal_minor_certificates":spectral_checks,
                      "zero_mode_control":{"vacuum":str(vacuum),"twelve_field_source":str(direct),
                                           "Fock_replay":str(replay)},"passed":True},indent=2))


if __name__=="__main__":
    main()
