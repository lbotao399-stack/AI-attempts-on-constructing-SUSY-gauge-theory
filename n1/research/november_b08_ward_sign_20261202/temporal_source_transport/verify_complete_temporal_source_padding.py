#!/usr/bin/env python3
"""Exact ordered algebra checks for complete temporal source padding.

These auxiliary finite matrices test the operator identities. They do not
replace any physical Wilson field, compute an interacting gauge integral,
or establish a source-plane comparison omitted from the analytic proof.
All four Majorana output rows and every Fock state of each stated fixture
are retained. Arithmetic is rational except for the symbolic scalar
maximization identity, which is checked as an algebraic formula.
"""

from fractions import Fraction
import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp


CHECKS = 0


def check(condition, description):
    global CHECKS
    if not condition:
        raise AssertionError(description)
    CHECKS += 1


def source_rows(first, second):
    """Full four-row Majorana adjunction family, including adjoint rows."""
    return [second.H, -first.H, first, second]


def row_matrix_action(matrix, rows):
    return [sum((matrix[i, j] * rows[j] for j in range(4)), sp.zeros(4))
            for i in range(4)]


def add_rows(left, right):
    return [left[i] + right[i] for i in range(4)]


def source_norm(transfer, rows, period, separation, span):
    """Full two-arc trace, with the source span removed from both arcs."""
    return sp.expand(sum((row.H * transfer**(separation-span) * row
                         * transfer**(period-separation-span)).trace()
                        for row in rows))


def raw_pair(transfer, left, right, period, separation, left_span, right_span):
    check((left_span + right_span) % 2 == 0, "integral common gap")
    gap = (left_span + right_span) // 2
    return sp.expand((left * transfer**(period-separation-gap) * right
                      * transfer**(separation-gap)).trace())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-cache', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    identity = sp.eye(4)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    zero = sp.zeros(2)
    gamma0 = sp.BlockMatrix([[zero, sp.eye(2)], [sp.eye(2), zero]]).as_explicit()
    adjunction = sp.BlockMatrix([[zero, epsilon], [-epsilon, zero]]).as_explicit()
    check(adjunction.T * adjunction == identity, "complete adjunction is unitary")
    check(gamma0 * adjunction == -adjunction * gamma0, "gamma0 anticommutation")

    annihilation = []
    for mode in range(2):
        matrix = sp.zeros(4)
        for state in range(4):
            if state & (1 << mode):
                sign = (-1)**((state & ((1 << mode) - 1)).bit_count())
                matrix[state ^ (1 << mode), state] = sign
        annihilation.append(matrix)
    for first in range(2):
        for second in range(2):
            check(annihilation[first] * annihilation[second].H
                  + annihilation[second].H * annihilation[first]
                  == (identity if first == second else sp.zeros(4)),
                  "full finite canonical anticommutator")

    number = [operator.H * operator for operator in annihilation]
    electric = source_rows(annihilation[0] * (2*identity + number[1]),
                           annihilation[1] * (identity + 3*number[0]))
    magnetic = source_rows(annihilation[1] * (3*identity - number[0])
                           + annihilation[0].H * number[1],
                           annihilation[0] * (identity + number[1])
                           - annihilation[1].H * number[0])
    current = add_rows(electric, magnetic)
    difference = [magnetic[i]-electric[i] for i in range(4)]
    for rows in (electric, magnetic, current, difference):
        expected = row_matrix_action(adjunction, rows)
        for i in range(4):
            check(rows[i].H == expected[i], "complete real source adjunction")

    # The non-diagonal positive fixture preserves full fermionic parity,
    # and it does not commute with the sources or with their cubic factors.
    transfers = [sp.diag(sp.Rational(3,4), sp.Rational(1,2),
                         sp.Rational(1,3), sp.Rational(1,4)),
                 sp.Matrix([[sp.Rational(3,4),0,0,sp.Rational(1,20)],
                            [0,sp.Rational(1,2),0,0],
                            [0,0,sp.Rational(1,3),0],
                            [sp.Rational(1,20),0,0,sp.Rational(1,4)]])]
    certificates = []
    for fixture_index, transfer in enumerate(transfers):
        for size in range(1,5):
            check(transfer[:size,:size].det() > 0, "positive full transfer")
            check((identity-transfer)[:size,:size].det() > 0,
                  "full transfer strictly below identity")
        check(any(transfer*row != row*transfer for row in current),
              "source really fails to commute with transfer")
        derivative = [(transfer**2*row-row*transfer**2)/2 for row in current]
        padded_difference = [transfer*row*transfer for row in difference]
        gamma_difference = row_matrix_action(gamma0, padded_difference)
        residual = [derivative[i]-sp.Rational(3,4)*gamma_difference[i]
                    for i in range(4)]
        for rows in (derivative, gamma_difference, residual):
            expected = row_matrix_action(-adjunction, rows)
            for i in range(4):
                check(rows[i].H == expected[i], "entire changed source adjunction")

        # Full original Ward strip identity, with every term retained in
        # the integrated B0 operator. The primary source establishes the
        # identity from the entire point-split polynomial, not from this
        # finite auxiliary construction.
        supercurrent = row_matrix_action(gamma0, difference)
        supercurrent_derivative = [
            (transfer**2*row-row*transfer**2)/2 for row in supercurrent]
        padded_current = [transfer*row*transfer for row in current]
        for i in range(4):
            check(supercurrent[i].H == row_matrix_action(-adjunction,supercurrent)[i],
                  "full supercurrent opposite adjunction")
            check(supercurrent_derivative[i].H
                  == row_matrix_action(adjunction,supercurrent_derivative)[i],
                  "full supercurrent divergence original adjunction")

        complete_ward_sources = []
        for mass in (sp.Rational(-15,16),sp.Rational(-1,2),sp.Rational(0),sp.Rational(2)):
            defect = [-supercurrent_derivative[i]-mass*padded_current[i]
                      for i in range(4)]
            action_defect = [defect[i]+mass*padded_current[i] for i in range(4)]
            for rows in (defect,action_defect):
                expected = row_matrix_action(adjunction,rows)
                for i in range(4):
                    check(rows[i].H == expected[i],
                          "entire Ward defect adjunction for real mass")
            for i in range(4):
                check(action_defect[i] == -supercurrent_derivative[i],
                      "complete physical Ward strip identity")
            complete_ward_sources.extend([defect,action_defect])

        for period in (36,39,48):
            original_separation = period//3
            shift = period//12
            inward_separation = original_separation + 2*shift
            current_base = source_norm(transfer,current,period,original_separation,2)
            derivative_inward = source_norm(transfer,derivative,period,inward_separation,4)
            exact_difference = (source_norm(transfer,current,period,inward_separation-2,2)
                                + source_norm(transfer,current,period,inward_separation+2,2)
                                - 2*source_norm(transfer,current,period,inward_separation,2))/4
            check(derivative_inward == exact_difference,
                  "full centered second difference with exact mixed term")
            check(current_base > 0, "original full current norm is strictly positive")
            bound = sp.Rational(2,shift*shift-1) * sp.Rational(shift-1,shift+1)**shift
            check(derivative_inward <= bound*current_base,
                  "complete derivative bound in the original current norm")
            check(bound <= sp.Rational(1,32), "all admitted chosen shifts give 1/32")
            for rows, span in ((current,2),(derivative,4),(residual,4),
                               *((rows,4) for rows in complete_ward_sources)):
                original_norm = source_norm(transfer,rows,period,original_separation,span)
                inward_norm = source_norm(transfer,rows,period,inward_separation,span)
                reflected_norm = source_norm(transfer,rows,period,period-original_separation,span)
                check(inward_norm <= original_norm, "full source inward contractivity")
                check(reflected_norm == original_norm, "both thermal arcs retained")
            full_ward_inward = source_norm(transfer,supercurrent_derivative,
                                          period,inward_separation,4)
            difference_base = source_norm(transfer,difference,period,original_separation,2)
            check(full_ward_inward <= bound*difference_base,
                  "entire centered action defect bound with exact source-plane denominator")
            # Independent raw trace checks fix the physical derivative sign.
            for a,b in ((0,1),(0,3),(2,0),(3,2)):
                raw = raw_pair(transfer,derivative[a],current[b],period,original_separation,4,2)
                expected = (raw_pair(transfer,current[a],current[b],period,original_separation+1,2,2)
                            - raw_pair(transfer,current[a],current[b],period,original_separation-1,2,2))/2
                check(raw == expected, "future minus past orientation in the original ordered trace")
            certificates.append({"fixture":fixture_index,"period":period,
                                 "inward_shift":shift,"bound":str(bound)})

    # Symbolic rational evaluation of the scalar maximum at coth(x)=k:
    # exp(-2x)=(k-1)/(k+1), sinh(x)^2=1/(k^2-1).
    for shift in range(2,21):
        exponential = Fraction(shift-1,shift+1)
        square_sinh = (1-exponential)**2/(4*exponential)
        maximum = 2*exponential**shift*square_sinh
        expected = Fraction(2,shift*shift-1)*exponential**shift
        check(maximum == expected, "exact scalar maximum substitution")
        if shift >= 3:
            check(maximum <= Fraction(1,32), "scalar maximum decreases beyond three")

    source_audit = {"performed":False,"reason":"--source-cache was not supplied"}
    if args.source_cache is not None:
        manifest = json.loads(Path(__file__).with_name('complete_temporal_transport_sources.json').read_text())
        source_audit = {"performed":True,"files":[],"byte_checks":0}
        for entry in manifest['sources']:
            data = (args.source_cache/entry['cache_file']).read_bytes()
            assert len(data) == entry['byte_count'], entry['cache_file']
            assert hashlib.sha256(data).hexdigest() == entry['sha256'], entry['cache_file']
            assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == entry['git_blob'], entry['cache_file']
            source_audit['byte_checks'] += 3
            source_audit['files'].append({'cache_file':entry['cache_file'],
                                          'git_blob':entry['git_blob'],
                                          'byte_count':len(data)})
    receipt = {"status":"PASS","assertions":CHECKS,
               "arithmetic":"exact integer and rational matrix arithmetic",
               "fixtures":"two full four-state parity-even transfers, all four source rows, linear and cubic odd marks",
               "scope":"ordered operator algebra, entire Ward strip adjunction, and inward derivative estimate; no original interacting gauge quadrature or initial small Ward/full-current comparison",
               "certificates":certificates,"source_byte_audit":source_audit,
               "checker_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    destination = args.output or Path(__file__).with_name("complete_temporal_source_padding_receipt.json")
    destination.write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,indent=2))


if __name__ == "__main__":
    main()
