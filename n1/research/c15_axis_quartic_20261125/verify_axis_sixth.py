#!/usr/bin/env python3
"""Exact sixth-order axial history calculation, including minimizer motion.

Uses the complete scalar stationary problem whose full-link lift is proved in
nonlinear_axis_reduction.md. No finite check is an all-depth analytic theorem.
"""
from fractions import Fraction as F
from pathlib import Path
import importlib.util
import json

spec = importlib.util.spec_from_file_location('quartic', Path(__file__).with_name('verify_axis_quartic.py'))
quartic = importlib.util.module_from_spec(spec)
spec.loader.exec_module(quartic)


def kernel6(z):
    m1, m2, m3, m4, m5 = [sum(v**k for v in z)/len(z) for k in range(1, 6)]
    return (m1**6/F(256)-3*m1**4*m2/F(256)+m1**3*m3/F(192)
            +m1**2*m2**2/F(128)-m1**2*m4/F(768)
            -m1*m2*m3/F(192)+m1*m5/F(1920)+m3**2/F(1152))


def kernel4_gradient(z):
    m1, m2, m3 = quartic.moments(z)
    return [(m1*m2/F(8)+m1*m1*v/F(8)-m3/F(24)
             -m1*v*v/F(8)-m1**3/F(8))/len(z) for v in z]


def response(y, depth):
    m = len(y)
    counts = [m*3**(depth-i) for i in range(depth+1)]
    offsets = [sum(counts[:i]) for i in range(depth)]
    n = sum(counts[:depth])
    matrix = [[F(0) for _ in range(n)] for _ in range(n)]
    rhs = [F(0)]*n

    def addrow(row, scale, target=F(0)):
        for a, u in row.items():
            rhs[a] += scale*u*target
            for b, v in row.items():
                matrix[a][b] += scale*u*v

    for x in range(counts[0]):
        addrow({x:F(-1), (x+1)%counts[0]:F(1)}, 27**depth)
    for i in range(1, depth+1):
        for x in range(counts[i]):
            row = {offsets[i-1]+3*x+r:F(1) for r in range(3)}
            if i == depth:
                addrow(row, 1, y[x])
            else:
                row[offsets[i]+x] = F(-1)
                addrow(row, 27**(depth-i))

    linear = quartic.solve(matrix, rhs)
    assert all(quartic.inner(row, linear) == v for row, v in zip(matrix, rhs))
    history = [linear[offsets[i]:offsets[i]+counts[i]] for i in range(depth)]+[y]
    difference = [history[0][(x+1)%counts[0]]-history[0][x] for x in range(counts[0])]
    fourth = -F(27**depth, 96)*sum(v**4 for v in difference)
    sixth_direct = F(27**depth, 11520)*sum(v**6 for v in difference)
    gradient = [F(0)]*n
    for x, v in enumerate(difference):
        gradient[x] += F(27**depth, 24)*v**3
        gradient[(x+1)%counts[0]] -= F(27**depth, 24)*v**3
    for i in range(1, depth+1):
        scale = 27**(depth-i)
        for x in range(counts[i]):
            z = [3*history[i-1][3*x+r]-history[i][x] for r in range(3)]
            fourth += scale*quartic.kernel4(z)
            sixth_direct += scale*kernel6(z)
            derivative = kernel4_gradient(z)
            for r, value in enumerate(derivative):
                gradient[offsets[i-1]+3*x+r] += 3*scale*value
            if i < depth:
                gradient[offsets[i]+x] -= scale*sum(derivative)

    cubic = quartic.solve(matrix, [-v for v in gradient])
    assert all(quartic.inner(row, cubic)+v == 0 for row, v in zip(matrix, gradient))
    sixth_relaxation = quartic.inner(gradient, cubic)/2
    assert sixth_relaxation <= 0
    # Check the independently minimized quartic polynomial from the input.
    target = quartic.full_history(y, depth)
    assert fourth == F(target['quartic'])
    # Evaluate the degree-six contribution after substituting the cubic shift.
    assert (quartic.inner(cubic, [quartic.inner(row, cubic) for row in matrix])/2
            +quartic.inner(gradient, cubic)) == sixth_relaxation
    result = {'depth':depth, 'profile':list(map(str,y)), 'history_coordinates':n,
              'quadratic':target['quadratic'], 'quartic':str(fourth),
              'sixth_at_linear_history':str(sixth_direct),
              'sixth_minimizer_correction':str(sixth_relaxation),
              'sixth_minimized':str(sixth_direct+sixth_relaxation),
              'nonzero_third_order_euler_residuals':0}
    if depth == 1:
        result['linear_history'] = list(map(str,linear))
        result['cubic_history'] = list(map(str,cubic))
    return result, history, cubic


def main():
    cases = [([F(1),F(-1)],1),
             ([F(1),F(-1,2),F(-1,2)],1),
             ([F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2)],1),
             ([F(2),F(-1,3),F(1,7)],1),
             ([F(1),F(-1)],2),
             ([F(1),F(-1)],3)]
    return {'coefficient_convention':'ordinary Taylor coefficient, including its factorial',
            'cases':[response(y, depth)[0] for y, depth in cases]}


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
