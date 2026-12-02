#!/usr/bin/env python3
"""Exact full-CAR, endpoint-coupling and physical-singlet checks.

This is not a gauge-integral evaluation or a check of a Ward sign.
The arbitrary-spin and all-volume statements are proved in the note.
"""
from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path

import sympy as sp


checks = 0


def check(claim):
    global checks
    assert claim
    checks += 1


def zero(matrix):
    return all(value == 0 for value in matrix.values())


def car(n=6):
    rows = []
    for mode in range(n):
        entries = {}
        bit = 1 << mode
        for ket in range(1 << n):
            if ket & bit:
                entries[ket ^ bit, ket] = (-1) ** ((ket & (bit-1)).bit_count())
        rows.append(sp.SparseMatrix(1 << n, 1 << n, entries))
    return rows


def norm2(matrix):
    return sp.simplify(sum(sp.conjugate(value)*value for value in matrix.values()))


def levi(a, b, c):
    return int(sp.LeviCivita(a, b, c))


def main():
    rows = car()
    eye = sp.SparseMatrix.eye(64)
    null = sp.SparseMatrix.zeros(64)
    for i in range(6):
        for j in range(6):
            check(zero(rows[i]*rows[j].T + rows[j].T*rows[i]
                       - (eye if i == j else null)))
            check(zero(rows[i]*rows[j] + rows[j]*rows[i]))
    rho = [sum((-sp.I*levi(a,b,c)*rows[3*s+b].T*rows[3*s+c]
                for b in range(3) for c in range(3) for s in range(2)), null.copy())
           for a in range(3)]
    rho2 = sum((r*r for r in rho), null.copy())
    for r in rho:
        check(r.H == r)
    for a in range(3):
        for b in range(3):
            check(zero(rho[a]*rho[b]-rho[b]*rho[a]
                       -sum((sp.I*levi(a,b,c)*rho[c] for c in range(3)), null.copy())))
    check(zero(rho2*(rho2-2*eye)*(rho2-6*eye)))
    p2 = rho2*(rho2-2*eye)/24
    p1 = -rho2*(rho2-6*eye)/8
    p0 = eye-p1-p2
    check([p.trace() for p in (p0,p1,p2)] == [8,36,20])
    for p in (p0,p1,p2):
        check(p.H == p and zero(p*p-p))
    charge_rows = [sum((rows[3*s+a]*rho[a] for a in range(3)), null.copy())
                   for s in range(2)]
    for s in range(2):
        check(charge_rows[s] == sum((rho[a]*rows[3*s+a] for a in range(3)), null.copy()))
    contact = sum((o.H*o+o*o.H for o in charge_rows), null.copy())
    check(contact == 3*rho2)

    # Original Weyl frame: gamma_0 off diagonal, C=gamma_2 gamma_0.
    i, identity, z = sp.I, sp.eye(2), sp.zeros(2)
    pauli = [sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-i],[i,0]]),sp.diag(1,-1)]
    gamma = [z.row_join(identity).col_join(identity.row_join(z))]
    gamma.extend(z.row_join(-i*s).col_join((i*s).row_join(z)) for s in pauli)
    epsilon = sp.Matrix([[0,1],[-1,0]])
    eta = [[rows[3+a].T, -rows[a].T, rows[a], rows[3+a]] for a in range(3)]
    # eta=(epsilon c^dagger,c) in each color, with both spin rows retained.
    reflection = -gamma[2]*gamma[0]*gamma[0]
    for a in range(3):
        check(all(eta[a][alpha].H == sum((reflection[alpha,b]*eta[a][b]
                         for b in range(4)), null.copy()) for alpha in range(4)))
    coefficients = {}
    for direction in range(3):
        matrix = gamma[0]*gamma[direction+1]
        for color in range(3):
            coefficients[direction,color] = [sum((matrix[a,b]*eta[color][b]
                                          for b in range(4)), null.copy()) for a in range(4)]
    for direction in range(3):
        for a in range(3):
            for b in range(3):
                actual = sum((left.H*right for left,right in
                              zip(coefficients[direction,a],coefficients[direction,b])), null.copy())
                expected = (2*eye if a == b else null.copy()) + sum(
                    (sp.I*levi(a,b,c)*rho[c] for c in range(3)),null.copy())
                check(actual == expected)
    for direction in range(3):
        for other in range(direction+1,3):
            for a in range(3):
                for b in range(3):
                    left,right = coefficients[direction,a],coefficients[other,b]
                    check(zero(sum((u.H*v+v.H*u for u,v in zip(left,right)),null.copy())))

    # An independent CAR normal-order implementation checks cross-site terms
    # without restricting the spectator Fock space to a few states.
    def product(x, y):
        result = {}
        for (creation_a,a), ca in x.items():
            for (creation_b,b), cb in y.items():
                if not creation_a and creation_b:
                    if a == b:
                        result[()] = result.get((),0)+ca*cb
                    key=((True,b),(False,a)); sign=-1
                else:
                    key=((creation_a,a),(creation_b,b)); sign=1
                    if creation_a == creation_b:
                        if a == b:
                            continue
                        if a > b:
                            key=tuple(reversed(key)); sign=-1
                result[key] = result.get(key,0)+sign*ca*cb
        return {k:sp.simplify(v) for k,v in result.items() if sp.simplify(v) != 0}
    def adjoint(x):
        return {(not creation,a):sp.conjugate(value) for (creation,a),value in x.items()}
    def linear(site,color,direction,alpha):
        parts=[{(True,6*site+3+color):1},{(True,6*site+color):-1},
               {(False,6*site+color):1},{(False,6*site+3+color):1}]
        matrix=gamma[0]*gamma[direction+1]
        return {key:matrix[alpha,b]*value for b,part in enumerate(parts)
                for key,value in part.items() if matrix[alpha,b] != 0}
    for direction in range(3):
        for other in range(3):
            for a in range(3):
                for b in range(3):
                    combined={}
                    for alpha in range(4):
                        left=linear(0,a,direction,alpha)
                        right=linear(1,b,other,alpha)
                        for poly in (product(adjoint(left),right),product(adjoint(right),left)):
                            for key,value in poly.items():
                                combined[key]=combined.get(key,0)+value
                    check(all(sp.simplify(value)==0 for value in combined.values()))

    # Every allowed coupling of this finite half-integer endpoint range.
    for twice_j in range(13):
        for twice_k in range(13):
            j,k=Fraction(twice_j,2),Fraction(twice_k,2)
            for twice_s in range(abs(twice_j-twice_k),twice_j+twice_k+1,2):
                s=Fraction(twice_s,2)
                difference=2*j*(j+1)+2*k*(k+1)-s*(s+1)
                check(difference >= (j-k)**2+j+k >= j+k)
    check(2*1*2+2*1*2-2*3 == 2)
    check(Fraction(2*3,2) == 3)

    # Full onsite 64-state matter space and both endpoint spin-1 spaces:
    # construct an exact gauge-spin-2 / matter-spin-2 physical singlet.
    plus=sp.Matrix([[0,sp.sqrt(2),0],[0,0,sp.sqrt(2)],[0,0,0]])
    angular=[(plus+plus.T)/2,(plus-plus.T)/(2*sp.I),sp.diag(1,0,-1)]
    out=[sp.kronecker_product(a,sp.eye(3)) for a in angular]
    incoming=[sp.kronecker_product(sp.eye(3),a) for a in angular]
    gauss=[a+b for a,b in zip(out,incoming)]
    difference=[a-b for a,b in zip(out,incoming)]
    gauge_high=sp.zeros(9,1);gauge_high[0]=1
    vacuum=sp.SparseMatrix(64,1,{(0,0):1})
    matter_high=(rows[0].T+sp.I*rows[1].T)*(rows[3].T+sp.I*rows[4].T)*vacuum
    gauge_lower=gauss[0]-sp.I*gauss[1]
    matter_lower=rho[0]-sp.I*rho[1]
    gauges=[gauge_lower**k*gauge_high for k in range(5)]
    matters=[matter_lower**k*matter_high for k in range(5)]
    singlet=sum(((-1)**k*gauges[k]*matters[4-k].T for k in range(5)),sp.zeros(9,64))
    for a in range(3):
        check(zero(gauss[a]*singlet+singlet*rho[a].T))
    scale=norm2(singlet)
    check(scale > 0)
    kinetic=sum(norm2(a*singlet) for a in difference)
    charge=sum(norm2(singlet*a.T) for a in rho)
    check(kinetic == 2*scale and charge == 6*scale)
    charge_contact=sum(norm2(singlet*o.T)+norm2(singlet*o.conjugate()) for o in charge_rows)
    check(charge_contact == 18*scale == 9*kinetic)
    electric_rows=[sum((difference[a]*singlet*coefficients[0,a][alpha].T
                       for a in range(3)),sp.zeros(9,64)) for alpha in range(4)]
    electric=sum(norm2(row) for row in electric_rows)
    check(electric == 2*kinetic+charge == 10*scale)
    check(charge_contact == sp.Rational(9,5)*electric)

    # Exact SU(2) plaquette derivative and uncertainty constants.
    generators=[-sp.I*s/2 for s in pauli]
    q,w1,w2,w3=sp.symbols('q w1 w2 w3',real=True)
    link=q*sp.eye(2)+sp.I*(w1*pauli[0]+w2*pauli[1]+w3*pauli[2])
    f=[sp.expand((a*link).trace()) for a in generators]
    check(f == [w1,w2,w3])
    check(sp.simplify(sum((a*a*link).trace() for a in generators)+sp.Rational(3,2)*q) == 0)
    check(Fraction(9,32)*3 == Fraction(27,32))
    check(Fraction(18)*Fraction(32,27) == Fraction(64,3))
    check(Fraction(6)*Fraction(32,27) == Fraction(64,9))
    epsilon_symbol=sp.Symbol('epsilon',positive=True)
    ratio=sp.Rational(64,9)*epsilon_symbol/(1-epsilon_symbol)**2
    check(sp.simplify(3*ratio/(2+ratio)-96*epsilon_symbol/
                       (9*(1-epsilon_symbol)**2+32*epsilon_symbol)) == 0)

    here=Path(__file__).resolve().parent
    proof=here/'gauss_electric_coercivity.md'
    result={'status':'PASS','exact_assertions':checks,
            'full_onsite_fock_dimension':64,'matter_spin_multiplicities':{'0':8,'1':36,'2':20},
            'sharp_gauss_constant':'3','sharp_charge_contact_constant':'9',
            'sharp_canonical_electric_constant':'9/5',
            'endpoint_fixture_dimension':9,'physical_singlet_total_dimension':576,
            'cross_site_car_checked':True,'all_four_spinor_rows_retained':True,
            'interacting_haar_integral_evaluated':False,'ward_sign_or_score_claim':False,
            'proof_sha256':hashlib.sha256(proof.read_bytes()).hexdigest(),
            'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
