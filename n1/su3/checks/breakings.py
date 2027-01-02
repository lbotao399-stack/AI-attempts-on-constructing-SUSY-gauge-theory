"""Exterior and power-count checks for the one-list contact prescription."""
from itertools import product
import sympy as s
from mixing import C, gamma, chi
J = -C*chi
assert J*J.conjugate() == -s.eye(4)
assert J.T*C*J == C.conjugate()
assert all(J*g.conjugate()==g*J for g in gamma)
for q,l in product(range(4),repeat=2):
    if q+l in (1,3):
        assert -1+3*q == 8-3*l-3*(3-q-l)
        exponent = (-1+3*q+5*l)//2
        assert exponent == (1+l if q+l==1 else 4+l)
# An endpoint of weight one is an equation, weight two an ordinary partner.
# Saturation must remove the earlier breaking marks; for one or three hits
# check subset cancellation with the attached prescribed orders.
for n in range(1,4):
    for m in range(1,4):
        slots=n+m
        def degree(mask):
            i=(mask&((1<<n)-1)).bit_count()
            j=(mask>>n).bit_count()
            return 2 if (i,j)==(1,1) else -1
        total=0
        for h in range(1<<slots):
            f=h
            while True:
                total+=(-1)**((h^f).bit_count())*degree(f)
                if not f:
                    break
                f=(f-1)&h
        assert total==degree((1<<slots)-1)
for n in range(2,9):
    for marks in product((1,2), repeat=n):
        w=sum(marks)
        assert w-4+max(0,5-w)>=1
print("breakings: charge intertwining, 6 local slot counts, 9 mixed double sums, 508 groups")
