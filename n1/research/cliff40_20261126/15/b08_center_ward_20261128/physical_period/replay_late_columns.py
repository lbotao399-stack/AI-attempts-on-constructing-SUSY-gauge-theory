"""Complete 48-sweep four-line fibers with the original Wilson and Majorana odds."""
import argparse
from fractions import Fraction as F
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'reviews'))
from check_column_spin_fibers import first_order_bounds, interpolate, original_products, over_interval, spin_rows
from column_fibers import read, sites
from replay_running_rows import log_bounds


def replay(path):
    data = read(path)
    first = first_order_bounds(path, data)
    expected = {(n,17100100+1000*(2*(n==39)+hot),hot,48,sign)
                for n in (36,39) for hot in (0,1) for sign in (-1,1)}
    assert set(data) == expected
    groups = {}
    for key, cols in sorted(data.items()):
        n, seed, hot, _, sign = key
        selected = sites(n, seed)
        assert set(cols) == set(selected) and len(selected) == {36:60,39:64}[n]
        q, rows = spin_rows(cols, selected, first, key)
        assert q < F(1,3) and min(x[-1] for x in cols.values()) > F(1,2048)
        # Open the exterior fundamental field at chord radius 2^-100.
        error = F(1,2**52)
        expanded = [[v-error if j%2==0 else v+error for j,v in enumerate(ch)] for ch in rows]
        groups.setdefault((n,sign), {})[hot] = expanded
    unit = F(1, 10**18)
    for (n, sign), pair in sorted(groups.items()):
        cold, hot = pair[0], pair[1]
        count = {36:60,39:64}[n]
        anchor = {36:F(7,500),39:F(1,100)}[n]
        odds_lower = anchor*n**4 - 24*(4*log_bounds(n)[1])*count - 6*count*log_bounds(2)[1] - 1
        assert odds_lower > 340
        # A likelihood ratio no greater than exp(250) leaves hot weight below 1/1024.
        d,p = over_interval(cold,hot,F(0),F(1,1024),64)
        def units(y):
            return y[0]//unit, -( (-y[1])//unit )
        print(n, sign, 'log cold/hot >', odds_lower//1, 'physical D, P x 10^18:', units(d), units(p))
        if n == 36:
            all_d, all_p = over_interval(cold,hot,F(0),F(1),128)
            assert all_d[1] < -2500000*unit and all_p[1] < -1800000*unit
        else:
            all_d,_ = over_interval(cold,hot,F(0),F(1),128)
            assert all_d[0] > 700000*unit and p[1] < -800000*unit
            left = original_products(interpolate(cold,hot,F(1,2)))[1]
            right = original_products(interpolate(cold,hot,F(3,4)))[1]
            assert original_products(cold)[1][1]<0<original_products(hot)[1][0]
            assert left[1]<0<right[0]
        print(n,sign, 'all-odds D x 10^18:',units(all_d))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable exact certificate assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, default=HERE/'ward_columns_late.xz', nargs='?')
    replay(parser.parse_args().archive)
