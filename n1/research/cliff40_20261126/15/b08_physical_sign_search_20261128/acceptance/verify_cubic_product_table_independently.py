#!/usr/bin/env python3
"""Independent complete small-period replay of the original cubic source table.

This compares the saved collected table with direct six-field Wick contractions
on every spatial sink of the complete N=3 thermal lattice. The original full
covariance is retained. This tests table algebra, not the separated-generator
identity (whose N=36 support condition is not imposed here).
"""
from pathlib import Path
from itertools import permutations, product
import importlib.util
import hashlib
import json
import time
import numpy as np
import sympy as s

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent / 'integrated_tuning'
spec = importlib.util.spec_from_file_location('source_table', ROOT/'verify_original_spatial_cubic_seed.py')
AUTHOR = importlib.util.module_from_spec(spec)
spec.loader.exec_module(AUTHOR)
THERMAL = AUTHOR.THERMAL
LOCAL = THERMAL.LOCAL
THERMAL.N = 3
P = THERMAL.MODULUS
ALL_PERMUTATIONS = list(permutations(range(3)))

def sign_of(p):
    return (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1,3))

def full_color_wick_factor(pairing):
    # Color order on each source is kept separate from Grassmann Wick order.
    color_sum = 0
    for left in ALL_PERMUTATIONS:
        right = [None]*3
        for i in range(3):
            right[pairing[i]] = left[i]
        color_sum += sign_of(left)*sign_of(right)
    wick_sign = -sign_of(pairing)
    assert color_sum == 6*sign_of(pairing)
    return wick_sign*color_sum

def source_terms(kind, imaginary_unit):
    terms = []
    for plane, edges in LOCAL.incidence().items():
        if kind == 'chi':
            first = LOCAL.GAMMA[plane[0]]*LOCAL.GAMMA[plane[1]]
        elif kind == 'T0':
            if plane[0] != 0:
                continue
            first = LOCAL.GAMMA[plane[1]]
        elif kind == 'S0':
            first = LOCAL.GAMMA[plane[0]]*LOCAL.GAMMA[plane[1]]*LOCAL.GAMMA[0]
        else:
            raise ValueError(kind)
        first = THERMAL.matrix(first, imaginary_unit)
        for (base, direction), coefficient in edges.items():
            last = THERMAL.matrix(LOCAL.CHARGE*(s.eye(4)-LOCAL.GAMMA[direction]), imaginary_unit)
            # Each coefficient is +/-1/4. Keep the common denominator16
            # outside the product of the two complete cubic sources.
            numerator = int(4*coefficient)
            tensor = np.einsum('os,tu->ostu', first, last) % P
            terms.append(((LOCAL.ZERO,base,LOCAL.shift(base,direction,1)), numerator, tensor))
    return terms

def one_pair(left, right, covariance, displacement, pairing):
    left_sites, left_sign, left_tensor = left
    right_sites, right_sign, right_tensor = right
    cross = [covariance(tuple(displacement[d]+left_sites[i][d]-right_sites[pairing[i]][d]
                              for d in range(4))) for i in range(3)]
    # Contract the left source successively. This does not use the author's
    # closed trace formulas or the author's right-source contraction routine.
    value = np.tensordot(left_tensor, cross[0], axes=(1,0)) % P  # o,t,u,a
    value = np.transpose(value,(0,3,1,2))                      # o,a,t,u
    value = np.tensordot(value, cross[1], axes=(2,0)) % P      # o,a,u,b
    value = np.transpose(value,(0,1,3,2))                     # o,a,b,u
    value = np.tensordot(value, cross[2], axes=(3,0)) % P      # o,a,b,c
    ordered_right = np.transpose(right_tensor,(0,)+(tuple(1+i for i in pairing)))
    value = (value.reshape(4,64)@ordered_right.reshape(4,64).T) % P
    return full_color_wick_factor(pairing)*left_sign*right_sign*value

def run():
    started=time.monotonic()
    paths = [ROOT/name for name in [
        'verify_original_flat_generator_jets.py',
        'verify_complete_thermal_cubic_covariance.py',
        'verify_original_spatial_cubic_seed.py',
        'complete_original_spatial_cubic_product_table.json']]
    pins = {str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    covariance, imaginary_unit, evidence = THERMAL.complete_covariance(1)
    right = source_terms('chi', imaginary_unit)
    lefts = {name: source_terms(name,imaginary_unit) for name in ['chi','T0']}
    assert len(right)==48 and len(lefts['chi'])==48 and len(lefts['T0'])==24
    readouts = [THERMAL.matrix(LOCAL.CHARGE,imaginary_unit),
                THERMAL.matrix(LOCAL.CHARGE*LOCAL.GAMMA[0],imaginary_unit)]
    summed = {name:np.zeros((4,4),dtype=np.int64) for name in lefts}
    for spatial in product(range(THERMAL.N),repeat=3):
        displacement=(1,)+spatial
        for name,left in lefts.items():
            local=np.zeros((4,4),dtype=np.int64)
            for source_left in left:
                for source_right in right:
                    for pairing in ALL_PERMUTATIONS:
                        local=(local+one_pair(source_left,source_right,covariance,displacement,pairing))%P
            summed[name]=(summed[name]+local)%P
    complete = []
    for name in ['chi','T0']:
        summed[name] = summed[name]*pow(16,-1,P)%P
        complete.extend(int(np.trace(readout@summed[name]%P))%P for readout in readouts)
    table = json.loads((ROOT/'complete_original_spatial_cubic_product_table.json').read_text())
    grouped = {tuple(tuple(f) for f in row['factors']):row['integer_coefficients'] for row in table['terms']}
    collected = AUTHOR.evaluate(grouped,covariance.position_coefficients,1)
    assert complete == collected,(complete,collected)
    assert all(hashlib.sha256(p.read_bytes()).hexdigest()==pins[str(p)] for p in paths),'Author input changed during replay'
    result = {'reviewer':'/root/acceptance_audit','system':'ChatGPT, GPT-6 Astra Pro',
              'input_commit':LOCAL.INPUT_COMMIT,'scope':'independent complete N=3 source-table identity only; no N=3 separated-generator claim',
              'period':THERMAL.N,'all_spatial_sink_sites':THERMAL.N**3,
              'retained_fermion_coordinates':12*THERMAL.N**4,'full_thermal_covariance':evidence,
              'four_readouts_direct':complete,'four_readouts_collected':collected,
              'all_four_spinor_outputs_retained':True,
              'all_original_source_edge_pairs':48*48+24*48,
              'six_color_and_Wick_pairings_per_pair':6,
              'source_sha256':pins,'all_passed':True,'elapsed_seconds_informational':int(time.monotonic()-started)}
    (HERE/'independent_small_period_cubic_replay.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2),flush=True)

if __name__=='__main__':
    run()

