"""Exact one-axis verification of the source digit law, lifted moments and composition.
Four-axis law is coordinate product; path order multiplies labels, not endpoints.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod


def centered(L):
    return range(-(L-1)//2, (L-1)//2+1)


def run(n, ratios, orders):
    R = prod(ratios)
    ρ = tuple(prod(ratios[j+1:]) for j in range(len(ratios)))
    assert sum(q*(L-1) for q,L in zip(ρ,ratios)) == R-1
    assert sum(q*q*(L*L-1) for q,L in zip(ρ,ratios)) == R*R-1
    tails = tuple(tuple(product(centered(L), repeat=m-1)) for L,m in zip(ratios,orders))
    row_counts = Counter()
    row_square = Counter()
    col_counts = Counter()
    col_square = Counter()
    tail_col_counts = Counter()
    D_square = Counter()
    Y_square = Counter()
    for r in range(n):
        for d in product(*(centered(L) for L in ratios)):
            for tail in product(*tails):
                A = sum(q*a for q,a in zip(ρ,d))
                B = sum(q*sum(t) for q,t in zip(ρ,tail))
                X = A+B
                endpoint = (R*r+X) % (n*R)
                row_counts[r] += 1
                row_square[r] += X*X
                col_counts[endpoint] += 1
                col_square[endpoint] += X*X
                tail_col_counts[(endpoint,tail)] += 1
                D_square[endpoint] += A*A
                Y_square[endpoint] += B*B
    row_total = prod(L**m for L,m in zip(ratios,orders))
    tail_total = prod(L**(m-1) for L,m in zip(ratios,orders))
    assert all(row_counts[r] == row_total for r in range(n))
    assert all(col_counts[z] == tail_total for z in range(n*R))
    assert len(tail_col_counts) == n*R*tail_total
    assert set(tail_col_counts.values()) == {1}
    row_var = sum(Q(m*q*q*(L*L-1),12) for m,q,L in zip(orders,ρ,ratios))
    tail_var = sum(Q((m-1)*q*q*(L*L-1),12) for m,q,L in zip(orders,ρ,ratios))
    assert all(Q(row_square[r],row_total)==row_var for r in range(n))
    for z in range(n*R):
        da = Q(D_square[z],tail_total)
        ya = Q(Y_square[z],tail_total)
        x = Q(col_square[z],tail_total)
        ab = Q((R-1)**2,4)
        assert da <= ab and ya == tail_var
        excess = max(Q(0), x-da-ya)
        assert excess**2 <= 4*da*ya  # exact L2 triangle via Cauchy
    return sum(row_counts.values())


for n,L in product((1,2,4,7), (3,9)):
    for c in range(-3*n*L, 3*n*L+1):
        endpoints = {(L*r+d+c)%(n*L) for r in range(n) for d in range(L)}
        assert len(endpoints)==n*L

cases = ((1,(3,), (2,)), (2,(9,), (3,)), (3,(3,3),(2,3)),
         (2,(3,9),(2,2)), (3,(3,3,3),(2,2,2)), (2,(9,3),(2,2)), (2,(3,),(5,)), (1,(9,),(5,)), (1,(3,3),(5,6)))
print(f"PASS: exact centered digit, wrap, tail law, and moments on {sum(run(*p) for p in cases)} literal one-axis paths")
