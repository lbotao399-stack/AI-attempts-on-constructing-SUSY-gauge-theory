"""Finite checks for the rigid supersymmetry master equation and the compact-link test."""

from itertools import product
from pathlib import Path
from runpy import run_path

from sympy import (
    Function, I, LeviCivita, Matrix, Rational, cancel, conjugate, cos, diag,
    diff, eye, factor, pi, simplify, sin,
    sqrt, symbols, zeros,
)

source = run_path(str(Path(__file__).with_name("quartic_ward.py")))
gamma, charge = source["gamma"], source["charge"]
wedge, combine = source["wedge"], source["linear_combination"]


def slash(components):
    return sum((component * matrix for component, matrix in zip(components, gamma)), zeros(4))


def check_majorana_congruence():
    # The real odd vector h is the noncontact part of the native flat covariance.
    # The chosen momenta test parallel, orthogonal, and skew Clifford directions.
    for momentum, h in (
        ((1, 0, 0, 0), (2, 0, 0, 0)),
        ((1, 1, 0, 0), (1, -1, 0, 0)),
        ((1, 0, 2, 0), (-1, 2, 0, 1)),
    ):
        def substitution(sign):
            continuum = sign * I * slash(momentum)
            native = (eye(4) / 2 - sign * I * slash(h)).inv()
            assert (native + native.H - native.H * native).applyfunc(simplify) == zeros(4)
            relative = continuum.inv() * native
            radius = sqrt(simplify((relative.H * relative)[0, 0]))
            center = simplify(relative.trace() / 4)
            assert (relative.H * relative - radius**2 * eye(4)).applyfunc(simplify) == zeros(4)
            assert (relative + relative.H - 2 * center * eye(4)).applyfunc(simplify) == zeros(4)
            assert radius + center > 0
            root = (relative + radius * eye(4)) / sqrt(2 * (radius + center))
            assert (root**2 - relative).applyfunc(simplify) == zeros(4)
            return charge * continuum, charge * native, root

        original, target, plus = substitution(1)
        opposite, opposite_target, minus = substitution(-1)
        assert (opposite.T + original).applyfunc(simplify) == zeros(4)
        assert (opposite_target.T + target).applyfunc(simplify) == zeros(4)
        assert (minus.T * original * plus - target).applyfunc(simplify) == zeros(4)


def check_gauge_frames():
    # A nonzero momentum on the native odd 3^4 grid.
    phase = (-1 + I * sqrt(3)) / 2
    q = Matrix([phase - 1, conjugate(phase) - 1, 0, 0])
    mid = diag((1-I*sqrt(3))/2, (1+I*sqrt(3))/2, 1, 1)
    assert (mid*q).applyfunc(simplify) == I*sqrt(3)*Matrix([1, -1, 0, 0])
    # Also check the minimal rotation for unequal unit directions.
    first = Matrix([Rational(3, 5), Rational(4, 5), 0, 0])
    second = Matrix([Rational(5, 13), Rational(12, 13), 0, 0])
    skew = second * first.T - first * second.T
    rotation = eye(4) + skew + skew**2 / (1 + first.dot(second))
    assert rotation * first == second and rotation.T * rotation == eye(4)


def exterior_derivative(poly, index):
    result = {}
    bit = 1 << index
    for mask, value in poly.items():
        if mask & bit:
            result[mask ^ bit] = (-1)**((mask & (bit-1)).bit_count()) * value
    return result


def check_rigid_ghosts():
    # The two chiral superspace derivatives and the two opposite-chirality
    # multiplication operators realize the four generators on exterior words.
    eps = symbols("epsilon0:2")
    bar = symbols("bar0:2")
    momentum = Matrix([[1, 2-I], [2+I, -3]])
    for mask in range(4):
        def rigid(poly):
            terms = []
            for j in range(2):
                terms.append((eps[j], exterior_derivative(poly, j)))
                terms.append((2*sum(momentum[j, k]*bar[k] for k in range(2)),
                              wedge({1 << j: 1}, poly)))
            return combine(terms)

        square = rigid(rigid({mask: 1}))
        translation = 2*(Matrix(eps).T*momentum*Matrix(bar))[0]
        assert all(simplify(value - (translation if key == mask else 0)) == 0
                   for key, value in square.items())
        assert mask in square

    # Berezin pushforward of a nonconstant longitudinal antifield and ghost
    # at each of three colors: the coefficient is det(B), even with odd shifts.
    g, x, y, z = symbols("g x y z")
    colored = Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])
    pairing = diag(2, 3, 5) + g*colored
    upper = {0: 1}
    for row in range(3):
        shifted = {1 << (6+row): 1}
        shifted.update({1 << (3+j): pairing[row, j] for j in range(3)})
        upper = wedge(upper, {0: 1, **wedge({1 << row: 1}, shifted)})
    integrated = {mask >> 6: v for mask, v in upper.items() if mask & 63 == 63}
    assert len(integrated) == 1
    assert simplify(integrated[0] + pairing.det()) == 0
    assert pairing.det().subs(g, 0) == 30 and diff(pairing.det(), g).subs(g, 0) == 0


def check_graded_correction():
    # H z for the two odd modes is the left derivative of m*psi0*psi1.
    # psi2 is constant, x is a constant boson, y a nonconstant boson.
    x, y, m, h = symbols("x y m h", nonzero=True)
    psi = [{1 << j: 1} for j in range(3)]
    for degree, vertex in (
        (2, {0: x*y**2, 3: 2*x, 6: 3*y}),
        (3, {0: 2*y**3, 3: 5*y}),
        (4, {0: x*y**4, 3: 7*y**2}),
        (5, {0: y**5, 3: x*y**3}),
    ):
        boson = {mask: diff(value, y)/(degree*h) for mask, value in vertex.items()}
        change0 = combine([(-1/(degree*m), exterior_derivative(vertex, 1))])
        change1 = combine([(1/(degree*m), exterior_derivative(vertex, 0))])
        actual = combine([(h*y, boson), (m, wedge(change0, psi[1])),
                          (m, wedge(psi[0], change1))])
        assert all(simplify(actual.get(mask, 0)-vertex.get(mask, 0)) == 0
                   for mask in actual.keys() | vertex.keys())

    # The constant-field gluino substitution affects its dual as well.
    d = source["dirac_links"][0] + 2 * source["dirac_links"][4]
    c = source["color_spin_charge"]
    assert d.T*c == c*d
    assert (-d.T*c*d/4 - c*d**2/4) == -c*d**2/2


def check_compact_links():
    # Fundamental eigenphases at the staggered Cartan configuration. The lower
    # color diagonal entry is the inverse of the upper. Keep all edge orientations.
    w = symbols("w", nonzero=True)  # w=exp(-i t/2)
    def edge(x, axis, step):
        return w**(step*(-1)**(x % 2)) if axis == 1 else 1

    def path(x, instructions):
        out = 1
        for axis, step in instructions:
            out *= edge(x, axis, step)
            if axis == 0:
                x += step
        return out

    for x in (0, 1):
        clover = 0
        square = 0
        for first, second in product((-1, 1), repeat=2):
            face = path(x, ((0, first), (1, second), (0, -first), (1, -second)))
            skew = (face - 1/face)/2
            clover += first*second*skew
            # The Pauli norm is -4 times the upper fundamental skew eigenvalue squared.
            square += -4*(4*skew)**2 / 8
        assert simplify(clover) == 0
        assert factor(square + 8*(w**2-w**-2)**2) == 0  # 32 sin²(t) per site
    t = symbols("t", real=True)
    assert diff(32*sin(t)**2, t, 2).subs(t, 0) == 64
    # The log derivative between the two centered edge modes is forced by conjugacy.
    u = symbols("u", nonzero=True)
    k, p = symbols("k p", real=True)
    divided = I*(p-k)*u/(1-u)
    assert simplify(divided * (1/u-1) - I*(p-k)) == 0
    for n in (3, 5, 7):
        interior = Matrix(n, n, lambda i, j: int(j == i+1))
        interior[n-1, 0] = u
        assert interior.det() == (-1)**(n-1)*u
        assert (interior**n) == u*eye(n)
    assert (sin(t/2)/(t/2)).series(t, 0, 3).removeO() == 1 - t**2/24


def check_nyquist_images():
    # For (pi,0,0,0), every transverse nonzero reciprocal index has zero cell weight.
    n = symbols("n", integer=True)
    smoothing = Function("beta_even")
    for j in (-3, -1, 1, 2):
        assert (2*sin(pi*j)/(2*pi*j))**3 * smoothing((2*pi*j)**2) == 0

    def image_term(index):
        frequency = pi*(2*index + 1)
        # The even real Fourier transform of the smoothing function can be
        # left arbitrary at each squared frequency.
        weight = (2*sin(frequency/2)/frequency)**3 * smoothing(frequency**2)
        return -I*gamma[0] * (weight**2/frequency)

    term = image_term(n)
    frequency = pi*(2*n+1)
    assert (term + 64*I*gamma[0]*smoothing(frequency**2)**2/frequency**7).applyfunc(simplify) == zeros(4)
    assert (term + image_term(-n-1)).applyfunc(simplify) == zeros(4)
    covariance = eye(4)/2 + sum((image_term(j) for j in range(-4, 4)), zeros(4))
    assert covariance.applyfunc(simplify).inv() == 2*eye(4)


def check_cubic_primitive():
    # Two adjoint nonconstant Gaussian vectors, their odd antifields, and
    # three odd constant gauge ghosts. The Hessian is color invariant.
    field = symbols("z0:6")
    constant = symbols("A0:3")
    hessian = (2, 2, 2, 3, 3, 3)
    dual = [{1 << i: 1} for i in range(6)]
    ghosts = [{1 << (6 + i): 1} for i in range(3)]

    def d(poly):
        return combine([(hessian[i]*field[i], exterior_derivative(poly, i))
                        for i in range(6)])

    def h(poly):
        return combine([(Rational(1, hessian[i]),
                         wedge(dual[i], {word: diff(coefficient, field[i])
                                         for word, coefficient in poly.items()}))
                        for i in range(6)])

    def laplacian(poly):
        return combine([(1, {word: diff(coefficient, field[i])
                             for word, coefficient in exterior_derivative(poly, i).items()})
                        for i in range(6)])

    physical, gauge = [], []
    for i, j, k in product(range(3), repeat=3):
        sign = LeviCivita(i, j, k)
        if sign:
            physical.append((sign, {0: constant[i]*field[j]*field[3+k]}))
            for offset in (0, 3):
                gauge.append((sign*field[offset+k], wedge(dual[offset+i], ghosts[j])))
    for vertex in (combine(physical), combine(gauge)):
        assert vertex and d(vertex) == {} and laplacian(vertex) == {}
        primitive = combine([(Rational(1, 2), h(vertex))])
        defect = combine([(1, d(primitive)), (-1, vertex)])
        assert primitive and all(simplify(value) == 0 for value in defect.values())
        assert laplacian(primitive) == {} and h(primitive) == {}


def check_compact_orbit_density():
    # One nonzero momentum at angle 2*pi/3, polarized on the connection
    # axis; evaluate both charged colors of the logarithmic orbit derivative.
    phase = (-1 + I*sqrt(3))/2
    t = symbols("t", real=True)
    transverse_ratio = simplify(2*phase/(1-phase)**2)
    assert transverse_ratio == -Rational(2, 3)
    orbit_pair = (1 + transverse_ratio*(1-cos(t))) / (sin(t/2)/(t/2))**2
    pair_series = orbit_pair.series(t, 0, 4).removeO().expand()
    assert pair_series == 1 - t**2/4
    linear = simplify(-I*(1+phase)/(2*(1-phase)))
    first = diag(linear, -linear)
    second = -eye(2)/12
    assert (second-first**2/2).trace().simplify() == -Rational(1, 4)
    haar = (sin(t/2)/(t/2))**2
    assert haar.series(t, 0, 3).removeO() == 1-t**2/12


def check_constant_density_flow():
    # Differentiate every even and odd component of fY in the native 12|12
    # constant sector. An extra odd nonconstant factor keeps f even when needed.
    even = symbols("A0:12")
    odd = [{1 << i: 1} for i in range(12)]
    for p, q in ((0, 0), (2, 0), (1, 1), (0, 2), (3, 0), (1, 2), (0, 12)):
        mask = (1 << q)-1
        if q % 2:
            mask |= 1 << 12
        f = {mask: even[0]**p}
        terms = []
        for i in range(12):
            terms.append((1, {mask: diff(f[mask]*even[i], even[i])}))
            terms.append((Rational(1, 2), exterior_derivative(wedge(f, odd[i]), i)))
        divergence = combine(terms)
        divisor = 18 + p - Rational(q, 2)
        assert divisor >= 12 and combine([(1/divisor, divergence), (-1, f)]) == {}
    # Direct action of Y on a nonzero constant Yukawa monomial.
    yukawa = {3: even[0]}
    terms = [(1, {3: even[0]*diff(yukawa[3], even[0])})]
    for i in range(12):
        terms.append((-Rational(1, 2), wedge(odd[i], exterior_derivative(yukawa, i))))
    assert combine(terms) == {}


def check_sextic_constant_tests():
    parameter = symbols("t")
    e1, e2, e3 = eye(3).tolist()
    zero = [0, 0, 0]
    potential_rows = []
    pfaffian_rows = []
    for rows in ((e1, e2, zero, zero), (e1, e2, e3, zero), (e1, e1, e2, e3)):
        fields = Matrix(rows)
        gram = fields.T*fields
        trace = gram.trace()
        row_norms = diag(*(fields.row(i).dot(fields.row(i)) for i in range(4)))
        quartic = []
        pfaffian = []
        for change in (row_norms*fields, trace*fields, fields*gram):
            shifted = fields + parameter*change
            varied = shifted.T*shifted
            quartic.append(diff((varied.trace()**2-(varied**2).trace())/4, parameter).subs(parameter, 0))
            if gram.det():
                pfaffian.append(diff(varied.det(), parameter).subs(parameter, 0)/(trace*gram.det()))
        potential_rows.append(quartic)
        if pfaffian:
            pfaffian_rows.append(pfaffian)
        assert quartic[1] - 2*quartic[2] == 6*gram.det()
    values = Matrix(potential_rows)
    assert values == Matrix([[2, 4, 2], [6, 18, 6], [10, 40, 14]]) and values.det() == 48
    assert Matrix([[1, 2, -1]])*values == Matrix([[4, 0, 0]])
    assert Matrix(pfaffian_rows) == Matrix([[2, 6, 2], [Rational(3, 2), 6, 2]])

    fields = Matrix(4, 3, symbols("a0:12"))
    gram = fields.T*fields
    trace = gram.trace()
    for change, gluino, expected in (
        (trace*fields, -trace*eye(3)/2, 20), (fields*gram, gram-trace*eye(3)/2, 10)
    ):
        even = sum(diff(component, variable) for component, variable in zip(change, fields))
        assert simplify(even-4*gluino.trace()-expected*trace) == 0

    # At nonzero cell frequencies the native K is 1/|k|². Apply the
    # transverse Maxwell projector and check the surviving connection is closed.
    for label in ((1, 0, 0, 0), (1, -2, 0, 3), (-1, 1, 1, 1)):
        momentum = 2*pi*Matrix(label)
        norm_squared = momentum.dot(momentum)
        maxwell = norm_squared*eye(4)-momentum*momentum.T
        shifted = eye(4)-maxwell/norm_squared
        assert maxwell*shifted == zeros(4) and shifted*momentum == momentum


def check_sextic_holonomy():
    t = symbols("t")
    # A Schur expansion with a noncommuting low sampler and two independent
    # off-diagonal Dirac blocks. The high covariance contribution starts at t².
    low = t*Matrix([[0, 1], [-1, 0]]) + t**3*diag(1, -2)
    high_column = t**3*Matrix([1, 2])
    high_row = t**3*Matrix([[2, -1]])
    fine = low.row_join(high_column).col_join(high_row.row_join(Matrix([[1+t]])))
    low_sampler = Matrix([[1, t**2], [2*t**2, 1]])
    sampler = low_sampler.row_join(t*Matrix([1, 2]))
    dressed = (sampler*fine.inv()*sampler.T).inv()
    reference = low_sampler.inv().T*low*low_sampler.inv()
    differences = [cancel(coefficient) for coefficient in dressed-reference]
    for coefficient in differences:
        numerator, denominator = coefficient.as_numer_denom()
        assert denominator.subs(t, 0) != 0
        assert all(numerator.expand().coeff(t, j) == 0 for j in range(4))
    assert any(coefficient != 0 for coefficient in differences)

    # Compare a finite-grid second derivative with exact selection of winding
    # modes. These finite harmonics are test data, not a model for the native r.
    spectrum = {1: 1, 3: 2, 6: -Rational(1, 3)}
    for period in (3, 5):
        grid = 0
        winding = 0
        for frequency, amplitude in spectrum.items():
            grid += -period**3*frequency**2*amplitude*sum(
                cos(2*pi*frequency*j/period) for j in range(period))
            if frequency % period == 0:
                winding -= period**6*(frequency//period)**2*amplitude
        assert simplify(grid-winding) == 0
        assert winding == (-486 if period == 3 else 0)
    magnitude = symbols("r", positive=True)
    assert magnitude**2 / magnitude**6 * magnitude**4 == 1

    # Divergence of fR in the six positive and six negative chiral components.
    chiralities = (1,)*6 + (-1,)*6
    odd = [{1 << i: 1} for i in range(12)]
    for indices, weight in (((0, 1), 2), ((6, 7), -2)):
        quadratic = {sum(1 << i for i in indices): 1}
        divergence = combine([
            (-sign, exterior_derivative(wedge(quadratic, odd[i]), i))
            for i, sign in enumerate(chiralities)
        ])
        assert combine([(Rational(1, weight), divergence), (-1, quadratic)]) == {}
    yukawa = wedge(odd[0], odd[6])
    assert combine([(sign, wedge(odd[i], exterior_derivative(yukawa, i)))
                    for i, sign in enumerate(chiralities)]) == {}

    # The full-volume sign uses native minus transported. Check the polynomial
    # gradient on all twelve Pauli entries and the rank-two normalization.
    fields = Matrix(4, 3, symbols("u0:12"))
    gram = fields.T*fields
    trace = gram.trace()
    potential = (trace**2-(gram**2).trace())/4
    gradient = 2*potential*fields + trace*(trace*fields-fields*gram)
    for variable, entry in zip(fields, gradient):
        assert (diff(trace*potential, variable)-entry).expand() == 0
    sample = Matrix([[1, 0, 0], [0, 1, 0], [0, 0, 0], [0, 0, 0]])
    assert (trace*potential).subs(dict(zip(fields, sample))) == 1
    # The relative obstruction is a fifth-degree germ in the constant links.
    scale = symbols("scale")
    at_rank_two = dict(zip(fields, scale * sample))
    assert gradient.subs(at_rank_two) == 3 * scale**5 * sample
    # Select one Weyl ghost and one color. Invertibility makes the test
    # independent of the common phase of the Euclidean spatial Weyl block.
    spatial_weyl = gamma[0][:2, 2:]
    first_component = Matrix([1, 0])
    dotted_component = spatial_weyl.inv() * first_component
    link_coefficient = (first_component.T * spatial_weyl * dotted_component)[0]
    assert gradient[0, 0].subs(at_rank_two) * link_coefficient == 3 * scale**5


if __name__ == "__main__":
    check_majorana_congruence()
    check_gauge_frames()
    check_rigid_ghosts()
    check_graded_correction()
    check_compact_links()
    check_nyquist_images()
    check_cubic_primitive()
    check_compact_orbit_density()
    check_constant_density_flow()
    check_sextic_constant_tests()
    check_sextic_holonomy()
    print("Opposite-momentum Majorana congruences, transverse link frames, and four rigid generators passed.")
    print("Berezin elimination, colored tadpole, graded cubic-to-quintic corrections, and constant gluino dressing passed.")
    print("Compact clover vanishes, plaquette action 32 sin(t)^2 per site, Hessian lower bound 64, and seam winding passed.")
    print("Paired native reciprocal images, cubic gauge and physical BV primitives, compact orbit coefficient -1/4, and 12|12 density flow passed.")
    print("Sextic constant-field evaluation determinant 48, Pfaffian condition, and divergences 20T and 10T passed.")
    print("Low/high Schur cubic, finite-grid winding coefficient, rank-two normalization, chiral Berezin flow, and fourth-order defect gradient passed.")
    print("Rank-two fifth-degree coefficient of the projected rigid variation: 3.")
