#!/usr/bin/env python3
"""Exact finite tests of two-cut full thermal quadratic comparisons.

Auxiliary complete thermal matrices only. No Wilson eigenvalue, physical
Haar integral, or actual current-relative margin is assigned or evaluated.
"""
from fractions import Fraction
import json
import sympy as s

N = 36
t = 12
short = 11
I = s.I


def same(a, b):
    assert a.shape == b.shape
    assert all(s.simplify(x) == 0 for x in a-b)


def column(a):
    # Four outputs, both gamma-zero adjoint signs and odd fermion parity.
    return (a, a, I*a, I*a)


def edge(n, i, j, value=1):
    a = s.zeros(n)
    a[i, j] = a[j, i] = value
    return a


def hform(eigenvalues, x, y, cut, band=False):
    z = sum(v**N for v in eigenvalues)
    value = 0
    for a in range(4):
        for i, r in enumerate(eigenvalues):
            for j, q in enumerate(eigenvalues):
                ratio = max(r/q, q/r)
                if band and not (2 <= ratio <= 4):
                    continue
                value += r**(cut-2)*q**(N-cut-2)*s.conjugate(x[a][i,j])*y[a][i,j]
    return s.simplify(value/(N**3*z))


def qform(eigenvalues, x, y, cut, band=False):
    return s.simplify((hform(eigenvalues, x, y, cut-1, band)
                       -hform(eigenvalues, x, y, cut+1, band))/2)


def gram(form, vals, columns, cut, band=False):
    return s.Matrix([[form(vals, x, y, cut, band) for y in columns]
                     for x in columns])


def psd_two(a):
    same(a.H, a)
    assert a[0,0] >= 0 and a[1,1] >= 0 and a.det() >= 0


def cosh_log(q, n):
    return (q**n+q**(-n))/2


def sinh_log(q, n):
    return (q**n-q**(-n))/2


def pairq(ratio, cut):
    # Complete two-orientation weight, eigenvalues 1 and ratio^-1.
    return (1-ratio**(-2))*(ratio**(-(cut-3))
                  -ratio**(-(N-cut-3)))/2


def run():
    vals = [s.Rational(1), s.Rational(1,2), s.Rational(1,4),
            s.Rational(1,4), s.Rational(1,8)]
    parity = s.diag(1,-1,-1,1,-1)
    current = edge(5,0,1)+edge(5,0,2)+edge(5,2,3)
    extra = edge(5,3,4)
    magnetic = current/8+extra/16
    electric = current-magnetic
    for a in (current, magnetic, electric):
        same(parity*a*parity, -a)
    chi, b, e = map(column, (current, magnetic, electric))
    assert hform(vals, chi, chi, t)-hform(vals, chi, chi, t, True) > 0
    assert current[3,4] == 0 and magnetic[3,4] != 0
    a = s.Rational(N,2)-t
    beta = s.Rational(N,2)-short
    upper_q = a/beta
    lower_h = cosh_log(s.Rational(4), a)/cosh_log(s.Rational(4), beta)
    lower_q = sinh_log(s.Rational(4), a)/sinh_log(s.Rational(4), beta)
    upper_h_band = cosh_log(s.Rational(2), a)/cosh_log(s.Rational(2), beta)
    upper_q_band = sinh_log(s.Rational(2), a)/sinh_log(s.Rational(2), beta)
    # Full real source Gram, including both mixed entries.
    qs = gram(qform, vals, [e,b], short)
    qt = gram(qform, vals, [e,b], t)
    assert qs[0,1] != 0 and qs[1,0] != 0
    psd_two(upper_q*qs-qt)
    hs_band = gram(hform, vals, [e,b], short, True)
    ht_band = gram(hform, vals, [e,b], t, True)
    psd_two(ht_band-lower_h*hs_band)
    psd_two(upper_h_band*hs_band-ht_band)
    qs_band = gram(qform, vals, [e,b], short, True)
    qt_band = gram(qform, vals, [e,b], t, True)
    psd_two(qt_band-lower_q*qs_band)
    psd_two(upper_q_band*qs_band-qt_band)
    # Exactly the fixed target band [log 2, log 4], no shrinking.
    k = sinh_log(s.Rational(2),1)*(s.Rational(2)**t-1)/(s.Rational(2)**t+1)
    bs = qform(vals,b,b,short)
    bt = qform(vals,b,b,t)
    his = hform(vals,chi,chi,short,True)
    hit = hform(vals,chi,chi,t,True)
    certificate = s.factor(upper_q*bs/(k*lower_h*his))
    actual_test = s.factor(bt/(k*hit))
    assert 0 < actual_test <= certificate < 1
    rho = s.factor(bt/qform(vals,chi,chi,t))
    direct_bound = s.factor(upper_q*bs/(lower_q*qform(vals,chi,chi,short,True)))
    assert rho <= direct_bound
    # Exact scalar full-pair checks at several rational eigenvalue ratios.
    checked_ratios = [s.Rational(x) for x in (2,3,4,5,16,64)]
    for r in checked_ratios:
        assert 0 < pairq(r,t)/pairq(r,short) < upper_q
    # Reverse-cut negative control: small longer-cut B/G need not transport.
    ratio = s.Rational(16)
    v2 = [s.Rational(1),s.Rational(1,2),s.Rational(1),1/ratio]
    xc = column(edge(4,0,1))
    xb = column(edge(4,2,3,ratio**5/64))
    long_rho = s.factor(qform(v2,xb,xb,13)/qform(v2,xc,xc,13))
    target_rho = s.factor(qform(v2,xb,xb,12)/qform(v2,xc,xc,12))
    formula_long = (1-ratio**(-2))*(1-ratio**(-10))/(3*(1-s.Rational(2)**(-10)))
    formula_target = ratio*(1-ratio**(-2))*(1-ratio**(-12))/(6*(1-s.Rational(2)**(-12)))
    assert long_rho == formula_long and target_rho == formula_target
    assert 0 < long_rho < 1 < target_rho
    # Zero-gap ordinary current has not been reused as positive Q mass.
    zero = column(edge(5,2,3))
    assert hform(vals,zero,zero,t) > 0 and qform(vals,zero,zero,t) == 0
    return {
      'status':'pass', 'arithmetic':'exact SymPy rationals and Gaussian integers',
      'sympy':s.__version__, 'N':N, 'target_cut':t, 'supplier_cut':short,
      'fixed_band':['log(2)','log(4)'], 'four_output_columns':4,
      'full_pair_scalar_ratios_checked':len(checked_ratios),
      'mixed_orders_retained':2, 'equal_gap_ordinary_mass_retained':True,
      'magnetic_only_transition_retained':True,
      'target_B_over_g0c2':str(actual_test),
      'supplier_upper_bound':str(certificate),
      'full_magnetic_norm_factor':str(upper_q),
      'band_current_norm_factor':str(lower_h),
      'reverse_cut_control_longer_B_over_G':str(long_rho),
      'reverse_cut_control_target_B_over_G':str(target_rho),
      'scope':'finite auxiliary trace identities only; analytic theorem is conditional on actual same-mass supplier data',
    }

if __name__ == '__main__':
    print(json.dumps(run(), indent=2, sort_keys=True))
