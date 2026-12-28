"""Independent Boolean-cube check for the P07 bounded-score certificate."""
from itertools import product
from fractions import Fraction as Q
from math import prod


def integer_h4(rows):
    # Direct labelled-copy formula; no symmetry or multiset reduction.
    same = sum(rows[i][0]*rows[i][1]*rows[i][2] for i in range(4))
    double = sum(rows[i][0]*rows[j][1]*rows[j][2]
                 + rows[i][1]*rows[j][0]*rows[j][2]
                 + rows[i][2]*rows[j][0]*rows[j][1]
                 for i in range(4) for j in range(4) if i != j)
    distinct = sum(rows[i][0]*rows[j][1]*rows[k][2]
                   for i in range(4) for j in range(4) for k in range(4)
                   if len({i, j, k}) == 3)
    return 3*same - 2*double + 3*distinct


vertices = list(product((0, 1), repeat=3))
values = [integer_h4(rows) for rows in product(vertices, repeat=4)]
assert len(values) == 4096
assert min(values) == -9 and max(values) == 12
low_witness = next(rows for rows in product(vertices, repeat=4) if integer_h4(rows) == -9)
high_witness = next(rows for rows in product(vertices, repeat=4) if integer_h4(rows) == 12)
print('PASS 4096 labelled Boolean vertices: 12 h4 in [-9,12]')
print('minimum witness:', low_witness)
print('maximum witness:', high_witness)


def moment(p, fields):
    return sum((p[i]*prod(vertices[i][j] for j in fields) for i in range(8)), Q(0))


def corner_p(p):
    a, b, d = (moment(p, (j,)) for j in range(3))
    return (moment(p, (0,1,2))-2*(a*moment(p, (1,2)) + b*moment(p, (0,2))
            + d*moment(p, (0,1))) + 6*a*b*d)


# Coefficients checked by an independently expanded product law.
for offset in range(1, 8):
    raw = [Q(1+((i+offset)*(i+2*offset)) % 13) for i in range(8)]
    p = [x/sum(raw) for x in raw]
    expectation = sum((prod(p[k] for k in indices) * Q(integer_h4([vertices[k] for k in indices]), 12)
                       for indices in product(range(8), repeat=4)), Q(0))
    assert expectation == corner_p(p)
print('PASS expectation coefficients in seven exact, nonuniform product-copy laws')

# The analogous second-degree corner certificate.
second = []
for x1, y1, x2, y2 in product((0,1), repeat=4):
    second.append(2*x1*y2+2*x2*y1-x1*y1-x2*y2)
assert min(second) == -1 and max(second) == 2
print('PASS 16 second-degree Boolean vertices: 2 h2 in [-1,2]')

print('With multilinearity and the corner transform, the certificates imply universal constants 4 and 8.')
print('This proves bounded-score algebra, not physical spatial mixing.')
