"""Replay the static Ward Jacobian modulo 1009 and over the whole real mass cap."""
from fractions import Fraction as F
from itertools import combinations
from math import ceil, floor


P = 1009
HALF = pow(2, -1, P)
DIRAC_SCALE = 450
MAGNETIC_SCALE = 15**4
ELECTRIC_SCALE = 15**2


def zeros(rows, cols):
    return [[0] * cols for _ in range(rows)]


def product(left, right):
    columns = list(zip(*right))
    return [[sum(x*y for x, y in zip(row, col))
             for col in columns] for row in left]


def cross(x, y):
    return [x[(i+1) % 3]*y[(i+2) % 3] - x[(i+2) % 3]*y[(i+1) % 3]
            for i in range(3)]


def spin_matrices():
    # Printed gamma matrices in physical_period/ward.cpp.
    perm = [(0,1,2,3), (3,2,1,0), (3,2,1,0), (2,3,0,1)]
    phase = [(0,0,2,2), (1,1,3,3), (0,2,2,0), (1,3,3,1)]
    gamma = [zeros(4, 4) for _ in range(4)]
    for axis in range(4):
        for i in range(4):
            gamma[axis][i][perm[axis][i]] = (1, 1j, -1, -1j)[phase[axis][i]]
    return gamma


def solve(matrix, source):
    """Solve all four columns and check the original residual in the prime field."""
    n = len(matrix)
    work = [a+b for a, b in zip(matrix, source)]
    for i in range(n):
        pivot = next(j for j in range(i, n) if work[j][i] % P)
        work[i], work[pivot] = work[pivot], work[i]
        inv = pow(work[i][i], -1, P)
        row = [(x*inv) % P for x in work[i]]
        work[i] = row
        for j, other in enumerate(work):
            factor = other[i] % P
            if j != i and factor:
                work[j] = [(x-factor*y) % P for x, y in zip(other, row)]
    result = [row[n:] for row in work]
    assert [[x % P for x in row] for row in product(matrix, result)] == source
    return result


def stencil():
    # Gaussian integers throughout. All component products and sums in this
    # assembly are below 2**25, hence the quarter phases are exact in binary64.
    n = 9
    gamma = spin_matrices()
    links = [(11,8,-6,2), (10,0,10,-5), (12,0,0,9)]
    assert all(sum(x*x for x in link) == 15**2 for link in links)
    axes = [[int(i == j) for i in range(3)] for j in range(3)]
    rotations = []
    for scalar, *vec in links:
        # Adjoint rotation columns are the rotated coordinate colors.
        columns = [[(2*scalar**2-15**2)*unit[i] + 2*vec[i]*vec[j]
                    + 2*scalar*cross(vec, unit)[i] for i in range(3)]
                   for j, unit in enumerate(axes)]
        rotations.append(list(zip(*columns)))

    matrix = zeros(12*n, 12*n)
    source = zeros(12*n, 4)
    magnetic = zeros(4, 12)
    electric = [zeros(4, 12) for _ in axes]
    for i, j in combinations(range(3), 2):
        a, b = links[i], links[j]
        area = cross(a[1:], b[1:])
        assert 25*sum(v*v for v in area) == 4*15**4
        blade = product(gamma[i+1], gamma[j+1])
        for spin in range(4):
            for col in range(4):
                for k in range(3):
                    amp = 4*a[0]*b[0]*area[k]*blade[spin][col]
                    source[3*spin+k][col] += amp
                    magnetic[spin][3*col+k] += amp
    for direction, unit in enumerate(axes):
        for j, link in enumerate(links):
            clover = cross(unit, link[1:])
            for spin in range(4):
                for col in range(4):
                    for k in range(3):
                        amp = 4*link[0]*clover[k]*gamma[j+1][spin][col]
                        electric[direction][spin][3*col+k] += amp

    # At U0=I only the mixing sink is differentiated. Magnetic source and
    # both background sinks are read on the zero-spatial-momentum Dirac block.
    for h in range(n):
        for s in range(4):
            for k in range(3):
                row = 12*h+3*s+k
                matrix[row][row] = 4*DIRAC_SCALE
                for u in range(4):
                    for ell in range(3):
                        entry = sum((int(s == u)-gamma[j+1][s][u])*r[k][ell]
                                    +(int(s == u)+gamma[j+1][s][u])*r[ell][k]
                                    for j, r in enumerate(rotations))
                        col = 12*h+3*u+ell
                        matrix[row][col] -= entry
                # The temporal forward projector is (1-gamma0)/2.
                target = h + (-1 if gamma[0][s][s] == 1 else 1)
                matrix[row][12*(target % n)+3*s+k] = (-1 if 0 <= target < n else 1)*DIRAC_SCALE

    supercurrent = [[x*gamma[0][i//3][i//3] for i, x in enumerate(row)]
                    for row in magnetic]
    sinks = [(magnetic, MAGNETIC_SCALE), (supercurrent, MAGNETIC_SCALE)]
    sinks.extend((e, ELECTRIC_SCALE) for e in electric)
    return matrix, source, sinks


def replay(inputs, mass):
    t = 3
    gamma = spin_matrices()
    assert pow(469, 2, P) == P-1

    def reduce(mat, scale):
        inv = pow(scale, -1, P)
        return [[(int(x.real)+469*int(x.imag))*inv % P for x in row] for row in mat]

    raw, rhs, sinks = inputs
    matrix, source = reduce(raw, DIRAC_SCALE), reduce(rhs, MAGNETIC_SCALE)
    for i in range(len(matrix)):
        matrix[i][i] = (matrix[i][i]+mass) % P
    magnetic, supercurrent, *electric = [reduce(a, q) for a, q in sinks]

    column = solve(matrix, source)
    mass_column = solve(matrix, [[-x % P for x in row] for row in column])

    def reading(sink, solution, difference):
        # Gamma1 Gamma3 composed with conjugation fixes each gamma, the real
        # adjoint rotations and the spin traces. The rational traces are real.
        times = [(t+1, HALF), (t-1, -HALF)] if difference else [(t, 1)]
        diagonal = [sum(weight*sink[s][j]*solution[12*h+j][s]
                        for h, weight in times for j in range(12)) for s in range(4)]
        return -sum(diagonal) % P, -sum(gamma[0][s][s]*diagonal[s] for s in range(4)) % P

    def det(a, b):
        return (a[0]*b[1]-a[1]*b[0]) % P

    c = reading(magnetic, column, False)
    s = reading(supercurrent, column, True)
    dm_s = reading(supercurrent, mass_column, True)
    tau = [reading(e, column, True) for e in electric]
    dm_tau = [reading(e, mass_column, True) for e in electric]
    gradients = [(det(v, s), (det(w, s)+det(v, dm_s)) % P)
                 for v, w in zip(tau, dm_tau)]
    return c, tau[2], s, det(tau[2], s), det(c, tau[2]), det(c, s), det(*gradients[:2])


def propose(matrix, rhs):
    """Binary floating candidates, used only before the integer residual check."""
    n = len(matrix)
    work = [row[:] + b[:] for row, b in zip(matrix, rhs)]
    for i in range(n):
        pivot = max(range(i, n), key=lambda j: abs(work[j][i]))
        work[i], work[pivot] = work[pivot], work[i]
        norm = work[i][i]
        work[i][i:] = [x/norm for x in work[i][i:]]
        for j, row in enumerate(work):
            if j != i and row[i]:
                factor = row[i]
                row[i:] = [a-factor*b for a, b in zip(row[i:], work[i][i:])]
    return [row[n:] for row in work]


def real_cap(inputs):
    matrix, source, sinks = inputs
    dyadic = 2**48
    radius = F(1, 2592)
    size = len(matrix)
    # On each nonreal AP frequency ||G|| <= 1/|sin p0| < 3. Indeed
    # 3(1/3)-4(1/3)^3 = 23/27 < sin(pi/3), proving sin(pi/9)>1/3.
    # At p0=pi the Hermitian part is at least 2. Here G is the mass-zero inverse.
    assert 4*23**2 < 3*27**2 and 15**2 >= 2*size

    def norm_square(z):
        return int(z.real)**2+int(z.imag)**2

    assert all(sum(norm_square(row[j]) for row in source) <= (32*MAGNETIC_SCALE)**2
               for j in range(4))
    assert all(sum(map(norm_square, row)) <= (32*q)**2 for sink, q in sinks for row in sink)
    matrix_rows = [[(j, int(z.real), int(z.imag)) for j, z in enumerate(row) if z]
                   for row in matrix]
    floating = [[z/DIRAC_SCALE for z in row] for row in matrix]
    proposal_rhs = [[z/MAGNETIC_SCALE for z in row] for row in source]

    def readings(candidate):
        all_sinks = []
        for idx, (sink, q) in enumerate(sinks):
            times = [(3, 2)] if idx == 0 else [(4, 1), (2, -1)]
            trace = []
            for spin, row in enumerate(sink):
                value = 0
                for h, w in times:
                    for j, z in enumerate(row):
                        xr, xi = candidate[12*h+j][spin]
                        value += w*(int(z.real)*xr-int(z.imag)*xi)
                trace.append(F(-value, 2*q*dyadic))
            all_sinks.append((sum(trace), sum(trace[:2])-sum(trace[2:])))
        return all_sinks

    coefficients, errors = [], []
    previous = None
    column_error = F(0)
    for degree in range(6):
        trial = propose(floating, proposal_rhs)
        candidate = [[(round(z.real*dyadic), round(z.imag*dyadic)) for z in row]
                     for row in trial]
        maximum = 0
        for i, row in enumerate(matrix_rows):
            for col in range(4):
                real, imag = 0, 0
                for j, a, b in row:
                    xr, xi = candidate[j][col]
                    real += a*xr-b*xi
                    imag += b*xr+a*xi
                if degree == 0:
                    z = source[i][col]
                    real = MAGNETIC_SCALE*real-DIRAC_SCALE*dyadic*int(z.real)
                    imag = MAGNETIC_SCALE*imag-DIRAC_SCALE*dyadic*int(z.imag)
                else:
                    pr, pi = previous[i][col]
                    real = MAGNETIC_SCALE*(real+DIRAC_SCALE*pr)
                    imag = MAGNETIC_SCALE*(imag+DIRAC_SCALE*pi)
                maximum = max(maximum, abs(real), abs(imag))
        residual = F(maximum, DIRAC_SCALE*MAGNETIC_SCALE*dyadic)
        column_error = 3*(15*residual+column_error)
        errors.append(column_error)
        coefficients.append(readings(candidate))
        previous = candidate
        proposal_rhs = [[-complex(xr, xi)/dyadic for xr, xi in row] for row in candidate]

    def row_bounds(idx, derivative=False):
        start = int(derivative)
        # The four spin columns each cost a sink norm <=32. The kth true
        # Taylor column has norm <=32*3**(k+1). Sum the geometric tail.
        u = 3*radius
        tail = 96*(18*u**5/(1-u)**2 if derivative else u**6/(1-u))
        multipliers = [(k if derivative else 1)*radius**(k-start) for k in range(start,6)]
        total_error = 128*(tail+sum(w*errors[k] for k,w in enumerate(multipliers,start)))
        bounds = []
        for spin in range(2):
            center = coefficients[start][idx][spin]
            width = total_error+sum(w*abs(coefficients[k][idx][spin])
                                    for k,w in enumerate(multipliers[1:], start+1))
            bounds.append((center-width, center+width))
        return bounds

    def times(x, y):
        values = [a*b for a in x for b in y]
        return min(values), max(values)

    def det(x, y):
        a, b = times(x[0],y[1]), times(x[1],y[0])
        return a[0]-b[1], a[1]-b[0]

    c, s, dm_s = row_bounds(0), row_bounds(1), row_bounds(1,True)
    gradients = []
    for j in range(2,5):
        v = row_bounds(j)
        a, b = det(row_bounds(j,True),s), det(v,dm_s)
        gradients.append((det(v,s), (a[0]+b[0],a[1]+b[1])))
    checks = [(gradients[2][0],10**8, (5947,5956)),
              (det(c,row_bounds(4)),10**8, (335,338)),
              (det(c,s),10**7, (9793,9809)),
              (det(*gradients[:2]),10**13, (-933,-783))]
    for (lo,hi), unit, expected in checks:
        assert (floor(unit*lo),ceil(unit*hi)) == expected
    print('Whole cap: third-axis numerator and denominator derivatives, static and mass minors passed.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    lower = -pow(2592, -1, P) % P
    expected = {0: ((595,411), (0,988), (648,926), 491,622,104,629),
                lower: ((331,288), (0,882), (276,257), 746,341,534,41)}
    inputs = stencil()
    for mass, witness in expected.items():
        assert replay(inputs, mass) == witness
        print('mass residue', mass, 'P, delta and two minors', witness[3:])
    real_cap(inputs)
