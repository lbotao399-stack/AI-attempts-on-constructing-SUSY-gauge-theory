"""Check the oriented Schur elimination with every even border of a charged example."""

from itertools import combinations

from sympy import Matrix, Rational, diag, eye, factor, symbols, zeros


def pfaffian(matrix):
    assert matrix == -matrix.T
    if matrix.rows == 0:
        return 1
    total = 0
    for column in range(1, matrix.cols):
        if matrix[0, column]:
            keep = [i for i in range(1, matrix.cols) if i != column]
            total += (-1)**(column + 1) * matrix[0, column] * pfaffian(matrix.extract(keep, keep))
    return total


def join(upper_left, upper_right, lower_left, lower_right):
    return upper_left.row_join(upper_right).col_join(lower_left.row_join(lower_right))


def check_marked_schur():
    mass = Rational(1, 3200)
    charge = join(zeros(2), eye(2), -eye(2), zeros(2))
    lift = diag(Rational(1, 40), 0, Rational(1, 40), 0)
    checks = 0
    signs = []
    for hopping in (0, 2*mass, 3*mass):
        kernel = Matrix([[-mass, hopping], [-hopping, 4*mass]])
        original = diag(kernel, kernel.T)
        fast = original + lift**2
        retained = eye(4) - lift*fast.inv()*lift
        defect = (lift * fast.inv().T * (fast + fast.T - lift**2) * fast.inv() * lift)
        assert eye(4) - retained.T*retained == defect
        assert defect.is_positive_semidefinite and (fast+fast.T-2*mass*eye(4)).is_positive_semidefinite
        assert pfaffian(charge*fast)/pfaffian(charge) > 0
        signs.append((kernel.det() > 0, kernel.det() < 0))
        for degree in (0, 2, 4):
            for slots in combinations(range(4), degree):
                source = eye(4).extract(range(4), slots)
                direct = join(charge*original, source, -source.T, zeros(degree))
                # Integrate the original variable first, with its external rows still attached.
                external = (charge*lift).row_join(source)
                other = diag(charge, zeros(degree))
                reduced = other + external.T*(charge*fast).inv()*external
                assert reduced[:4, :4] == charge*retained
                assert pfaffian(charge*fast)*pfaffian(reduced) == pfaffian(charge)*pfaffian(direct)
                checks += 1
    assert signs == [(False, True), (False, False), (True, False)]
    return checks


def check_pressure():
    mass, eta, c, z = symbols("a eta c z", positive=True)
    margin = 4*mass*z**2-mass*(1-z)**2-c*(1-z**2)
    assert (margin - (z+1)*((c+3*mass)*z-(c+mass))).expand() == 0
    assert factor(((2-mass)/(2+mass))**2 - (1-mass)/(1+mass)) == (
        2*mass**3/((mass+2)**2*(mass+1)))
    assert (eta/(2+eta)).subs(eta, Rational(1, 3)) == Rational(1, 7)
    assert (2*eta/(1-eta)).subs(eta, Rational(1, 3)) == 1
    assert 2592*5183-2591*5185 == 1
    # Singular-pair products for a genuinely partial lift, including a kernel.
    price = Rational(1, 3200)
    for value in (Rational(1, 3), Rational(2591, 2592)):
        for entry in (-price, 0, price/2, 4*price):
            # The second pair has nonunit fractional lift; all entries are rational.
            entries = (entry, 5*price)
            additions = (2*price, price/3)
            weight = lo = hi = 1
            for d, addition in zip(entries, additions, strict=True):
                m = d + addition
                assert m >= price
                weight *= m*max(value, abs(d/m))
                lo *= max(price*value/(2+value), abs(d))
                hi *= max(2*price*value/(1-value), abs(d))
            assert lo <= weight <= hi


def check_constants():
    mass = Rational(1, 2592)
    assert Rational(4, 50) + Rational(5, 6) < 1
    assert (24**2)*3*mass < Rational(5, 6)**2
    assert Rational(1, 8) + Rational(1, 2*50) < Rational(1, 2)
    angle = Rational(3, 51)
    assert angle**2/2-angle**4/24 > 7*mass/2
    threshold = mass**2/(512*204**2)
    assert (8*204)**2*2*threshold == (mass/2)**2
    for period in (2502, 2547, 2550, 2598, 2601):
        boxes, long_intervals = divmod(period, 50)
        assert boxes >= long_intervals
        assert (boxes-long_intervals)*50 + long_intervals*51 == period


if __name__ == "__main__":
    print(check_marked_schur(), "exact even-source identities, including the singular field")
    check_pressure()
    print("Residual clipping sandwich and endpoint pressure thresholds passed")
    check_constants()
    print("Neumann boundary count, inverse decay and fixed-endpoint constants passed")
