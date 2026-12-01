"""Exact full-saturation source metric check, with every auxiliary Fock state.

This checks the determinant factor for a non-unit determinant metric, complex
pairing, and noncommuting matrices. It does not remove any physical modes.
"""
import json
import sympy as s

def run():
    annihilator0=s.zeros(4);annihilator0[0,1]=1;annihilator0[2,3]=1
    annihilator1=s.zeros(4);annihilator1[0,2]=1;annihilator1[1,3]=-1
    metric=s.Matrix([[2,1],[1,2]])
    pairing=s.Matrix([[0,s.I],[-s.I,0]])
    assert metric*pairing!=pairing*metric
    kappa=s.Rational(1,8)
    spatial=2*kappa*metric.inv()
    exterior=s.eye(4)
    exterior[1:3,1:3]=metric
    exterior[3,3]=metric.det()
    pair_exponential=s.eye(4)-pairing[0,1]*annihilator0*annihilator1
    density=spatial.det()*pair_exponential*exterior*pair_exponential.H
    root=s.zeros(4)
    even=s.Matrix([[4,3*s.I],[-3*s.I,3]])
    evenroot=(even+s.sqrt(3)*s.eye(2))/s.sqrt(7+2*s.sqrt(3))
    oddroot=(metric+s.sqrt(3)*s.eye(2))/s.sqrt(4+2*s.sqrt(3))
    for first in range(2):
        for second in range(2):
            root[[0,3][first],[0,3][second]]=evenroot[first,second]
            root[first+1,second+1]=oddroot[first,second]
    root=root*s.sqrt(spatial.det())
    assert s.simplify(root*root-density)==s.zeros(4)
    assert s.simplify(density.inv()[0,0]-1/spatial.det())==0
    # Original canonical lambda factors cancel the coherent source factors.
    complete_source=annihilator0*annihilator1*density*annihilator0.H*annihilator1.H
    inserted=s.simplify(root.inv()*complete_source*root.inv())
    squared=s.simplify(inserted.H*inserted)
    eigenvalues=squared.eigenvals()
    assert eigenvalues=={s.Integer(0):3,s.Integer(9):1}
    vacuum=root.inv()*s.Matrix([1,0,0,0])
    assert s.simplify(inserted*vacuum+metric.det()*vacuum)==s.zeros(4,1)
    return {
        "scope":"complete auxiliary two-mode Fock source algebra",
        "metric":[[2,1],[1,2]],
        "metric_determinant":"3",
        "pairing_12":"I",
        "metric_and_pairing_commute":False,
        "kappa":"1/8",
        "spatial_matrix_determinant":"1/48",
        "source_degree":4,
        "squared_insertion_eigenvalues":{"0":3,"9":1},
        "exact_insertion_norm":"3",
        "transformed_vacuum_insertion_eigenvalue":"-3"
    }

if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))

