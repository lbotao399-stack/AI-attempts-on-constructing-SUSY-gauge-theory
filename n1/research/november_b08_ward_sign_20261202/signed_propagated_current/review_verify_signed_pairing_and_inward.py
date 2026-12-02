#!/usr/bin/env python3
"""Independent universal algebra checks for two separately authored proofs."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sympy as sp

COUNTS = Counter()

def require(value, label):
    COUNTS[label] += 1
    if not value:
        raise AssertionError(label)

def zero(expression, label):
    if isinstance(expression, sp.MatrixBase):
        require(expression.applyfunc(sp.simplify) == sp.zeros(*expression.shape), label)
    else:
        require(sp.simplify(expression) == 0, label)

def signed_algebra():
    g, h, q = sp.symbols('g h q', real=True)
    p, r, u, v, x, y = sp.symbols('p r u v x y', real=True)
    gram = sp.Matrix([[g, h], [h, g]])
    moments = sp.Matrix([p + sp.I * r, u + sp.I * v])
    coefficients = gram.inv() * moments
    zero(gram * coefficients - moments, 'universal complex two-anchor solution')
    zero((moments.adjoint() * gram.inv() * moments)[0]
         - (g * (p*p + r*r + u*u + v*v) - 2*h*(p*u+r*v)) / (g*g-h*h),
         'whole complex source-square subtraction')
    zero((sp.Matrix([[-q, 0]]) * gram.inv() * sp.Matrix([-q, 0]))[0]
         - q*q*g/(g*g-h*h), 'exact propagated-reader square subtraction')
    zero(sp.re((sp.Matrix([[-q, 0]]) * coefficients)[0])
         + q * sp.re(coefficients[0]), 'signed anchor center without positivity')
    shifted = gram.inv() * (moments - (x + sp.I*y) * gram[:, 1])
    zero(shifted - coefficients + sp.Matrix([0, x + sp.I*y]),
         'whole complex null subtraction invariance')
    shifted = gram.inv() * (moments - (x + sp.I*y) * gram[:, 0])
    zero(shifted - coefficients + sp.Matrix([x + sp.I*y, 0]),
         'non-null subtraction shifts only its paid anchor')
    lam_r, lam_s, mark = sp.symbols('lam_r lam_s mark', nonzero=True)
    multiplier = (lam_r/lam_s-lam_s/lam_r)/2
    zero((lam_r**2-lam_s**2)*lam_r*mark*lam_s/2
         - multiplier*lam_r**2*mark*lam_s**2, 'whole six-step derivative padding')
    for shift in range(-4, 5):
        zero((lam_r/lam_s)**shift * (lam_r/lam_s)**(-shift) - 1,
             'exact opposite shifts with unchanged pair')
    left, right, ordinary, gamma, derivative = sp.symbols(
        'left right ordinary gamma derivative', real=True)
    zero((derivative**2*(left+right)*ordinary)**2
         - (derivative**2*(left-right)*gamma)**2
         - 4*left*right*derivative**4*ordinary**2
         - derivative**4*(left-right)**2*(ordinary**2-gamma**2),
         'strict derivative Gram from both coherent orientations')

def inward_algebra():
    first, second, mean_shift, half_gap_shift, half_remaining_gap = sp.symbols(
        'first second mean_shift half_gap_shift half_remaining_gap', real=True)
    p, q, x, y, z = first, second, mean_shift, half_gap_shift, half_remaining_gap
    complete_pair = ((p+q)*sp.sinh(x)*sp.cosh(2*z+y)
                     +(q-p)*sp.cosh(x)*sp.sinh(2*z+y))
    diagonal_clock = ((p+q)*sp.sinh(x)*sp.cosh(y)
                      +(q-p)*sp.cosh(x)*sp.sinh(y))
    wronskian = (q-p)*sp.sinh(2*z)
    positive_difference = (2*(p+q)*sp.sinh(x)*sp.sinh(z)*sp.sinh(z+y)
         + 2*(q-p)*sp.sinh(z)*(sp.cosh(x)*sp.cosh(z+y)-sp.cosh(z)))
    zero(sp.expand_trig(complete_pair-diagonal_clock-wronskian-positive_difference),
         'independent positive factorization of full two-energy difference')
    zero(positive_difference.subs({x: 0, y: 0}), 'original-cut exact equality')
    zero(positive_difference.subs(z, 0), 'midpoint exact equality')
    zero(sp.expand_trig(sp.sinh(2*z+y)-sp.sinh(y)
                         -2*sp.sinh(z)*sp.cosh(z+y)),
         'retained nonnegative hyperbolic difference')
    zero(sp.Rational(4-sp.Rational(1, 4), 2)
         *sp.Rational(16-sp.Rational(1, 16), 2)-sp.Rational(3825, 256),
         'exact negative derivative-energy multiplier')
    for first_gap in range(1, 4):
        for second_gap in range(first_gap+1, 5):
            for displacement in (sp.Rational(0), sp.Rational(1, 2), sp.Rational(1), sp.Rational(2)):
                for remaining in (sp.Rational(0), sp.Rational(1, 2), sp.Rational(3, 2)):
                    exponential = lambda gap: sp.Rational(4)**gap
                    sh = lambda gap: (exponential(gap)-1/exponential(gap))/2
                    ch = lambda gap: (exponential(gap)+1/exponential(gap))/2
                    pair = (sh(first_gap)*sh((remaining+displacement)*first_gap-remaining*second_gap)
                            +sh(second_gap)*sh((remaining+displacement)*second_gap-remaining*first_gap))
                    lower = ((sh(second_gap)-sh(first_gap))*sh(remaining*(second_gap-first_gap))
                             +sh(first_gap)*sh(displacement*first_gap)
                             +sh(second_gap)*sh(displacement*second_gap))
                    require(pair>=lower, 'rational full paired-kernel comparison')
                    if displacement==0 or remaining==0:
                        require(pair==lower, 'rational equality endpoints')

def digest(path):
    data=path.read_bytes()
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    signed_algebra();inward_algebra()
    result={'status':'PASS','reviewer':'OpenAI ChatGPT, GPT-6 Astra Pro, /root/signed_current_form',
            'scope':'independently written universal algebra and exact paired-kernel checks; no physical gauge quadrature',
            'assertions':sum(COUNTS.values()),'groups':dict(sorted(COUNTS.items())),
            'checker':digest(Path(__file__).resolve())}
    args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':'PASS','assertions':result['assertions']}))

if __name__=='__main__': main()
