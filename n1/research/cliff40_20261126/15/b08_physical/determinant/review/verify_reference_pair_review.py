"""Independent exact checks of the all-period Ward-reference pair algebra.

Author: ChatGPT, GPT-6 Astra Pro, coordinating /root agent, for Li Botao.
All arithmetic below is rational. These finite checks accompany, and do
not replace, the analytic argument for arbitrary momenta and periods.
"""
from fractions import Fraction
from itertools import product
import json


def hyperbolic(exponential):
    return ((exponential + 1 / exponential) / 2,
            (exponential - 1 / exponential) / 2)


def mode(boson_half_exponential, fermion_half_exponential, twice_h):
    cb, sb = hyperbolic(boson_half_exponential ** 2)
    cf, sf = hyperbolic(fermion_half_exponential ** 2)
    chb, shb = hyperbolic(boson_half_exponential ** twice_h)
    chf, shf = hyperbolic(fermion_half_exponential ** twice_h)
    x, y, z = chb * chf, shb * shf, chb * shf
    dx = sb * cf * shb * chf + cb * sf * chb * shf
    dy = sb * cf * chb * shf + cb * sf * shb * chf
    dz = sb * cf * shb * shf + cb * sf * chb * chf
    explicit = []
    for shift in (2, -2):
        bc, bs = hyperbolic(boson_half_exponential ** (twice_h + shift))
        fc, fs = hyperbolic(fermion_half_exponential ** (twice_h + shift))
        explicit.append((bc * fc, bs * fs, bc * fs))
    assert (dx, dy, dz) == tuple((a-b)/2 for a, b in zip(*explicit))
    assert x * dx - z * dz == sb * cf * chb * shb
    return dict(x=x, y=y, z=z, dx=dx, dy=dy, dz=dz,
                chb=chb, shb=shb, sb=sb, cf=cf,
                uf=fermion_half_exponential)


def main():
    bosons = tuple(map(Fraction, ('1', '6/5', '3/2', '2')))
    fermions = tuple(map(Fraction, ('1', '11/10', '4/3', '7/4', '3')))
    scalar_ratios = tuple(map(Fraction, ('-1', '-1/3', '0', '2/3', '1')))
    pair_checks = signed_checks = mode_checks = 0
    for twice_h in (2, 3, 4, 5, 8, 16):
        modes = [mode(ub, uf, twice_h) for ub, uf in product(bosons, fermions)]
        mode_checks += len(modes)
        for left, right in product(modes, repeat=2):
            lhs = (left['x'] * right['dx'] + right['x'] * left['dx']
                   - left['z'] * right['dz'] - right['z'] * left['dz'])
            delta_cosh, _ = hyperbolic((right['uf']/left['uf']) ** twice_h)
            lower = (left['chb'] * right['chb'] * delta_cosh
                     * sum(m['sb'] * m['shb'] / m['chb'] / m['uf']**2
                           for m in (left, right)))
            assert lhs >= lower >= 0
            pair_checks += 1
            for a_left, a_right in product(scalar_ratios, repeat=2):
                signed = (left['x'] * right['dx'] + right['x'] * left['dx']
                          - a_left * a_right
                          * (left['z'] * right['dz'] + right['z'] * left['dz']))
                assert signed >= lhs
                signed_checks += 1

    # The scalar-ratio hypothesis cannot simply be omitted.
    invalid = mode(Fraction(6, 5), Fraction(2), 6)
    assert invalid['x'] * invalid['dx'] - 4 * invalid['z'] * invalid['dz'] < 0
    print(json.dumps({
        'status': 'PASS',
        'arithmetic': 'fractions.Fraction; no floating point',
        'exact_mode_addition_and_diagonal_checks': mode_checks,
        'exact_pair_lower_bounds': pair_checks,
        'signed_scalar_ratio_checks': signed_checks,
        'negative_control_abs_scalar_ratio_above_one': 'rejected',
        'scope': 'finite exact algebra only; analytic all-period proof reviewed separately'
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
