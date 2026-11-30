"""Exact check on the coarse antiperiodic Bloch sector of a flat Wilson field."""
from itertools import combinations

from sympy import Matrix, Rational, cancel, eye, ones, symbols


def check():
    # Coarse translation by three has eigenvalue -1 when N/3 is odd.
    shift = Matrix([[0, 1, 0], [0, 0, 1], [-1, 0, 0]])
    penalty = ones(3) / 3
    mass = symbols("m", positive=True)
    tau = (3*mass**2 + 7*mass + 3)/(3*mass**3 + 12*mass**2 + 16*mass + 9)
    endpoint = Rational(1, 2592)
    assert (1-tau).subs(mass, endpoint) == Rational(34848680545, 52278618241)
    for spin_shift in (shift, shift.T):
        fine = (1 + mass)*eye(3) - spin_shift
        clamp = fine + penalty
        assert penalty**2 == penalty and fine*penalty != penalty*fine
        assert cancel(fine.det()/clamp.det() - (1-tau)) == 0
        inv = clamp.subs(mass, endpoint).inv()
        transfer = penalty*inv*penalty
        scalar = tau.subs(mass, endpoint)
        assert transfer == scalar*penalty
        # The strict-pole contact transform applies on a positive test sector.
        contact = Rational(1, 3)
        field = fine.subs(mass, endpoint)
        original_contact = eye(3) + contact*field
        terminal_contact = eye(3) - contact*penalty
        transformed = field*original_contact.inv()
        transformed_clamp = transformed + penalty*terminal_contact.inv()
        assert terminal_contact*transformed_clamp*original_contact == field+penalty
        assert transformed_clamp.inv() == terminal_contact*inv*terminal_contact+contact*terminal_contact
        assert field.det()/(field+penalty).det() == transformed.det()/(
            terminal_contact.det()*transformed_clamp.det())
        # The norm floor only uses Re D >= m; this sector has a better floor.
        rho = 1/(1+endpoint)
        assert 0 < scalar < rho < 1
        exact = fine.subs(mass, endpoint).inv()
        partial = inv
        for q in range(1, 9):
            tail = inv*penalty*inv*scalar**(q-1)/(1-scalar)
            assert exact == partial + tail
            assert (transfer**q).trace() == scalar**q
            partial += inv*penalty*inv*scalar**(q-1)
    print("Both spin shifts: exact determinant, oriented sixth power, and 16 inverse tails passed.")


def check_singular_restoration():
    # In the charge doubling diag(M,M.T) the normalized Pfaffian is det(M)
    # and mixed marked coefficients are signed complementary minors of M.
    fine = Matrix([[0, 0, 0], [0, 1, 2], [0, -2, 1]])
    penalty = Matrix([[0, 0, 0], [0, 1, 0], [0, 0, 0]])
    sites = (0, 1)
    bonus = Rational(1, 7)
    mask = Matrix.diag(1, 1, 0)
    clamp = fine + penalty
    assert fine.det() == clamp.det() == 0
    augmented = fine + bonus*mask
    augmented_clamp = clamp + bonus*mask
    assert augmented.det() > 0 and augmented_clamp.det() > 0
    t = symbols("t")
    assert cancel((eye(3)-t*penalty*augmented_clamp.inv()).det()
                  - (augmented_clamp-t*penalty).det()/augmented_clamp.det()) == 0
    # A rank-one formal source differentiates the determinant into the
    # corresponding cofactor, including a nonzero cofactor at a singularity.
    for i, j in [(0, 0), (1, 2), (2, 1)]:
        source = Matrix.zeros(3)
        source[i, j] = t
        total = 0
        for size in range(len(sites)+1):
            for subset in combinations(sites, size):
                keep = [k for k in range(3) if k not in subset]
                total += (-bonus)**size*(augmented+source).extract(keep, keep).det()
        assert (total-(fine+source).det()).expand() == 0
    assert (fine + Matrix.diag(t, 0, 0)).det() == 5*t
    print("Singular vacuum and three marked-source mass-bonus expansions passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable exact-check assertions")
    check()
    check_singular_restoration()
