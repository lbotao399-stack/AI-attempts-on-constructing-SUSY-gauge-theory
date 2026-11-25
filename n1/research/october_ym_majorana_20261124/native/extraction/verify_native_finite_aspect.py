"""Exact radius-six image sum and the physical quartic cancellation/next sign."""
from fractions import Fraction as F
from itertools import product

radius = 6
partial = F(0)
for n in product(range(-radius,radius+1), repeat=4):
    r2 = sum(v*v for v in n)
    if 0 < r2 <= radius**2:
        v = F(n[0]*n[0], r2)
        partial += (1-12*v+16*v*v)/r2**3
assert 15 < partial < 16
assert 5*10*F(radius+1,radius)**6/(radius-1)**2 < 6
area = [ [ 0, -1], [ 1, 0] ]
closed_quadratic = -2*sum(t*t for row in area for t in row)
assert F(3,8)*F(1,8)*closed_quadratic + F(3,16) == 0
mean_squared_difference = F(2,3)-F(1,2)
closed_fourth = 4*(mean_squared_difference-F(1,2))
assert closed_fourth == -F(4,3)
assert F(3,8)*closed_fourth*F(1,2) == -F(1,4)
print('15 < finite radius-six image coefficient < 16; absolute image tail < 6')
print('quartic aspect coefficient cancels; sextic coefficient is -S/(4 pi^2), S > 9')
