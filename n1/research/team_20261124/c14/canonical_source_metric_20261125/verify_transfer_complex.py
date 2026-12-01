"""Independent exact complex-pairing check for the canonical source metric.

This auxiliary two-mode check retains its entire four-dimensional Fock space.
It tests adjoints and noncommuting coefficient matrices, not a Wilson-volume
or continuum theorem.
"""
import json
import sympy as s

def run():
    c0=s.zeros(4); c0[0,1]=1; c0[2,3]=1
    c1=s.zeros(4); c1[0,2]=1; c1[1,3]=-1
    annihilators=[c0,c1]
    identity=s.eye(4)
    metric=s.Matrix([[s.Rational(5,4),s.Rational(3,4)],
                     [s.Rational(3,4),s.Rational(5,4)]])
    pairing=s.Matrix([[0,3*s.I/2],[-3*s.I/2,0]])
    assert metric*pairing != pairing*metric
    exterior_metric=s.eye(4)
    exterior_metric[1:3,1:3]=metric
    pair_exponential=identity-pairing[0,1]*c0*c1
    density=pair_exponential*exterior_metric*pair_exponential.H
    root=s.zeros(4)
    root[0,0]=s.Rational(17,10)
    root[0,3]=3*s.I/5
    root[3,0]=-3*s.I/5
    root[3,3]=s.Rational(4,5)
    root[1:3,1:3]=(metric+s.eye(2))/s.sqrt(s.trace(metric)+2)
    assert s.simplify(root*root-density)==s.zeros(4)
    assert all(value.is_positive for value in root.eigenvals())
    transformed=[s.simplify(root.inv()*operator*root) for operator in annihilators]
    for first in range(2):
        for second in range(2):
            assert s.simplify(transformed[first]*transformed[second]
                              +transformed[second]*transformed[first])==s.zeros(4)
            assert s.simplify(transformed[first]*transformed[second].H
                              +transformed[second].H*transformed[first]
                              -metric[first,second]*identity)==s.zeros(4)
    canonical=annihilators+[operator.H for operator in annihilators]
    sources=transformed+[operator.H for operator in transformed]
    coefficients=s.Matrix([[s.simplify(s.trace(base.H*operator)/2)
                            for base in canonical] for operator in sources])
    assert s.simplify(coefficients*coefficients.H-s.diag(metric,metric.T))==s.zeros(4)
    positive_scalar=sum([operator*operator.H for operator in transformed],s.zeros(4))
    assert set(positive_scalar.eigenvals())=={
        s.Integer(0),s.Rational(1,2),s.Integer(2),s.Rational(5,2)}
    vacuum=root.inv()*s.Matrix([1,0,0,0])
    assert s.simplify(positive_scalar*vacuum-s.trace(metric)*vacuum)==s.zeros(4,1)
    filled=root*s.Matrix([0,0,0,1])
    assert s.simplify(positive_scalar*filled)==s.zeros(4,1)
    return {
        "scope":"auxiliary complete two-mode Fock algebra",
        "metric":[["5/4","3/4"],["3/4","5/4"]],
        "pairing_12":"3*I/2",
        "metric_and_pairing_commute":False,
        "full_source_gram_equals_diag_metric_and_transpose":True,
        "all_canonical_anticommutators_exact":True,
        "scalar_spectrum":["0","1/2","2","5/2"],
        "vacuum_eigenvalue":"5/2",
        "filled_eigenvalue":"0"
    }

if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))

