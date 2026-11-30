"""Check the determinant borders, the Majorana square and the singular endpoint."""
from itertools import combinations
from sympy import Matrix, Rational, Symbol, cancel, diag, eye, expand, zeros


def pfaffian(matrix):
    if not matrix.rows:
        return 1
    return sum((-1)**(other+1)*matrix[0, other]*pfaffian(
        matrix.minor_submatrix(0, other).minor_submatrix(other-1, 0))
               for other in range(1, matrix.rows))


def check_row_choices():
    for pairs in range(1, 5):
        slots = list(range(2*pairs))
        original = Matrix(2*pairs, 2*pairs, lambda i,j: ((3*i+j+1)**3+7*i*i*j) % 31)
        skew = original-original.T
        total = 0
        for left in combinations(slots, pairs):
            right = [j for j in slots if j not in left]
            inversions = sum(i > j for i in left for j in right)
            total += (-1)**inversions * skew[list(left), right].det()
        assert (-1)**(pairs*(pairs-1)//2)*total == 2**pairs*pfaffian(skew)
        assert pfaffian(skew)**2 == skew.det()


def check_removal():
    z = Symbol("z")
    block = Matrix([[3,-2,0], [-1,3,-1], [0,-2,3]])
    base = diag(block, block.T)
    defect = (1, 4)
    price = Rational(5, 3)
    projector = diag(0,1,0,0,1,0)
    actual = base-z*price*projector
    charge = Matrix.vstack(Matrix.hstack(zeros(3),eye(3)),Matrix.hstack(-eye(3), zeros(3)))
    sea = cancel(pfaffian(charge*actual)/pfaffian(charge*base))
    assert sea == 1-z and expand(actual.det()-base.det()*sea**2) == 0
    source, sink = [0], [2]
    inv = base.inv()
    physical = cancel(sea * actual.inv()[2,0])
    assert physical.subs(z,1) != 0 and actual.subs(z,1).det() == 0
    def border(g, rows, cols):
        return sum((-z*price)**len(subset)*g[rows+list(subset),cols+list(subset)].det()
                   for length in range(len(defect)+1) for subset in combinations(defect,length))
    weights = diag(1,2,4,1,2,4)
    tilted = weights*inv*weights.inv()
    assert cancel(border(inv, sink, source)-sea*physical) == 0
    assert cancel(border(tilted, sink, source)-4*sea*physical) == 0
    source, sink = [0,3], [2,5]
    assert cancel(border(inv,sink,source)-sea**2*actual.inv()[sink,source].det()) == 0
    assert cancel(border(tilted,sink,source)-16*border(inv,sink,source)) == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    check_row_choices()
    check_removal()
    print("Eight-slot Pfaffian row choices, two determinant borders, tilt, and a nonzero singular cofactor passed.")
