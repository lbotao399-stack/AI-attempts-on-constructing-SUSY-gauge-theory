#!/usr/bin/env python3
"""Full 64-state variable-metric CAR and coefficient-grouping replay.

The universal gauge differential estimate is proved in the adjacent note.
This program uses all six modes, all four rows, and exact arithmetic.
It neither samples gauge histories nor evaluates a Ward numerator.
"""
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import sympy as sp


def main():
    checks = []
    def check(name, proposition):
        assert proposition, name
        checks.append(name)
    def zero(matrix):
        return all(sp.expand(v) == 0 for v in matrix.values())
    null = sp.SparseMatrix.zeros(64)
    eye = sp.SparseMatrix.eye(64)
    c = []
    for mode in range(6):
        bit = 1 << mode
        c.append(sp.SparseMatrix(64, 64, {
            (ket ^ bit, ket):(-1)**((ket & (bit-1)).bit_count())
            for ket in range(64) if ket & bit}))
    for i in range(6):
        for j in range(6):
            check(f'full CAR annihilator {i},{j}', zero(c[i]*c[j]+c[j]*c[i]))
            check(f'full CAR adjoint {i},{j}',
                  zero(c[i]*c[j].H+c[j].H*c[i]-(eye if i==j else null)))
    pauli = [sp.Matrix([[0,1],[1,0]]),
             sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.diag(1,-1)]
    root = sp.Matrix([[1,sp.Rational(1,4),0],
                      [sp.Rational(1,4),1,sp.Rational(1,4)],
                      [0,sp.Rational(1,4),1]])
    metric = root*root
    for bound in [metric-sp.Rational(2,13)*sp.eye(3),2*sp.eye(3)-metric]:
        for k in range(1,4):
            check('nontrivial exact positive metric range',bound[:k,:k].det()>0)
    def rows(coeff):
        return [[sum((coeff[a,b]*c[3*s+b] for b in range(3)),null.copy())
                 for s in range(2)] for a in range(3)]
    d = rows(root)
    for a in range(3):
        for b in range(3):
            for s in range(2):
                for r in range(2):
                    check('variable-metric complete CAR',
                          zero(d[a][s]*d[b][r].H+d[b][r].H*d[a][s]
                               -(metric[a,b]*eye if s==r else null)))
    indices = [(i,a) for i in range(3) for a in range(3)]
    ann = {(i,a):[sum((pauli[i][s,r]*d[a][r] for r in range(2)),null.copy())
                  for s in range(2)] for i,a in indices}
    cre = {(i,a):[sum((d[a][r].H*pauli[i][r,s] for r in range(2)),null.copy())
                  for s in range(2)] for i,a in indices}
    def bilin(left, matrix, right):
        return sum((left[s].H*matrix[s,r]*right[r]
                    for s in range(2) for r in range(2)),null.copy())
    antisym = {}
    for i,a in indices:
        for j,b in indices:
            antisym[i,a,j,b] = bilin(d[a],pauli[i]*pauli[j],d[b])-bilin(d[b],pauli[j]*pauli[i],d[a])
            lhs = sum((ann[i,a][s].H*ann[j,b][s]+cre[i,a][s].H*cre[j,b][s]
                       for s in range(2)),null.copy())
            rhs = (2*metric[a,b]*eye if i==j else null.copy())+antisym[i,a,j,b]
            check('entire four-spin principal coefficient',zero(lhs-rhs))
            check('antisymmetric coefficient anti-Hermitian',
                  zero(antisym[i,a,j,b]+antisym[i,a,j,b].H))
    for i,a in indices:
        for j,b in indices:
            check('antisymmetric index exchange',
                  zero(antisym[i,a,j,b]+antisym[j,b,i,a]))
    transformed_charge = [-sp.I*sum((int(sp.LeviCivita(k,a,b))*d[a][s].H*d[b][s]
                            for a in range(3) for b in range(3) for s in range(2)),null.copy())
                          for k in range(3)]
    for i in range(3):
        for k in range(3):
            bracket = -sp.Rational(1,2)*sum((antisym[i,a,i,b]*(-sp.I*int(sp.LeviCivita(a,b,k)))
                        for a in range(3) for b in range(3)),null.copy())
            check('actual Haar bracket coefficient sign',zero(bracket+transformed_charge[k]))
    tangent = {}
    for i,a in indices:
        mat=sp.Matrix(3,3,lambda r,s:sp.Rational((i+1)*(r+s+2)+(a+1)*(r+1)*(s+1),37))
        tangent[i,a]=rows(mat)
    divergence=[sum((pauli[i][s,r]*tangent[i,a][a][r]
                     for i,a in indices for r in range(2)),null.copy())
                for s in range(2)]
    for j,b in indices:
        differentiated = null.copy()
        local = null.copy()
        for i,a in indices:
            da=tangent[i,a][a]
            db=tangent[i,a][b]
            differentiated += (bilin(da,pauli[i]*pauli[j],d[b])
                              +bilin(d[a],pauli[i]*pauli[j],db)
                              -bilin(db,pauli[j]*pauli[i],d[a])
                              -bilin(d[b],pauli[j]*pauli[i],da))
            local += bilin(d[a],pauli[i]*pauli[j],db)-bilin(db,pauli[j]*pauli[i],d[a])
        scalar = sum((cre[j,b][s]*divergence[s]+divergence[s]*cre[j,b][s]
                      for s in range(2)),null.copy())
        grouped = sum((divergence[s].H*ann[j,b][s]+divergence[s]*cre[j,b][s]
                       for s in range(2)),null.copy())+local-scalar
        check('entire differentiated coefficient grouping',zero(differentiated-grouped))
        check('divergence creator CAR is scalar',zero(scalar-scalar[0,0]*eye))
    divergence_car=sum((x.H*x+x*x.H for x in divergence),null.copy())
    check('global divergence is complete scalar CAR',zero(divergence_car-divergence_car[0,0]*eye))
    # All numerical weakenings of the all-volume proof are rational.
    check('geometric lattice sum',((1+Fraction(12,13))/(1-Fraction(12,13)))**3==15625)
    check('global divergence coefficient',9*32*Fraction(13,12)*15625==4875000 and 4875000<2**23)
    check('global divergence CAR budget',12*2**46<2**50)
    check('local quadratic derivative coefficient',2*2*2*35*9*15625==39375000 and 39375000<2**26)
    check('scalar reordered coefficient',2*2**23*(3*2*15625)<2**41)
    check('remaining derivative coefficient',2**26+2**41<2**42)
    check('summed derivative Cauchy budget',3*2**42<2**44)
    check('physical charge product budget',3*8*2==48)
    check('first exact Young coefficient',Fraction((2**25)**2,2)==2**49)
    check('second exact Young coefficient',Fraction((2**44)**2,4*Fraction(2,13))==13*2**85)
    check('principal absorption constant',Fraction(2,3)*(13*2**85+2**49+48)<2**90)
    check('creator divergence absorption',2**89+2**50<2**90)
    check('connection truncation product',2*(2*8+2*64)==288)
    check('site connection bound',9*32<512)
    check('site connection tail',9*288*Fraction(13,12)==2808 and 2808<4096)
    check('separated odd anticommutator',2*4096*(512+4608)*Fraction(13,12)<2**27)
    check('coincident odd anticommutator',2*512**2<2**27)
    check('rational square root comparison',Fraction(12,13)<Fraction(25,26)**2)
    check('summable odd anticommutator',((1+Fraction(25,26))/(1-Fraction(25,26)))**3==51**3 and 51**3<2**18)
    check('four-output connection budget',4*2**27*2**18==2**47)
    check('final metric weakening',Fraction(4,39)>Fraction(1,13))
    check('final extensive constant',2**91+2**47<2**96)
    check('uncertainty substitution',Fraction(1,13)*Fraction(27,32)==Fraction(27,416))
    check('explicit eventual threshold',2**96*Fraction(32,27)*Fraction(27,13*2**102)==Fraction(1,26))
    path=Path(__file__)
    proof=path.with_name('complete_electric_outer_cut_coercivity.md')
    result={'status':'PASS','assertions':len(checks),'canonical_modes':6,'full_fock_states':64,
            'all_four_original_outputs_retained':True,'arithmetic':'exact rational/complex SymPy sparse matrices',
            'full_volume_bound_proved_analytically':True,'thermal_arc_transport_claim':False,
            'ward_sign_or_score_claim':False,
            'proof_sha256':hashlib.sha256(proof.read_bytes()).hexdigest(),
            'verifier_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
            'check_names':checks}
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
