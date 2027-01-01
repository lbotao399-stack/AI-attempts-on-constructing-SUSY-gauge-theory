"""Exact tests of the smooth count on filtered maps, with additive noise."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import add, eye, product, solve, zero
from charge_scales import trace_count, lift_window, error_bound


def main():
    n = 7
    # The next cut adds one source dimension at a time. Order None denotes a kernel.
    orders = [0, 1, None, 2, 1, 3, None]
    tests = 0
    for scale in (127, 729, 8192):
        raw, left, right = zero(n,n), eye(n), eye(n)
        for j, order in enumerate(orders):
            if order is not None:
                raw[j][j] = Q((-1)**j, scale**(6*order))
            for i in range(j):
                left[i][j] = Q(i+1, 2*j+3)
                right[i][j] = Q((-1)**i, i+j+2)
        d0 = solve(left, product(raw, right))
        for off in (1,2,3):
            previous = {s: Q(0) for s in range(1,5)}
            for cut in range(1,n+1):
                d = [row[:cut] for row in d0]
                assert abs(trace_count(d, scale, 2*off)-1) < Q(1,100)
                for order in range(1,5):
                    value = lift_window(d, scale, order, off)
                    assert abs(value - orders[:cut].count(order)) < Q(1,100)
                    assert abs(value - previous[order] - (orders[cut-1] == order)) < Q(1,100)
                    previous[order] = value
                    noise = zero(n, cut)
                    noise[-1][-1] = eps = Q(1,scale**(6*order+off+1))
                    diff = lift_window(add(d,noise),scale,order,off) - value
                    assert abs(diff) <= error_bound(cut,scale,order,eps,off)
                    tests += 1
    print(f"Charge scales: {tests} nested rational counts and noise bounds passed")


if __name__ == "__main__":
    main()
