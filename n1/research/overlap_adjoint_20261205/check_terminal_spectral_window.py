"""Exact algebra controls for the two physical spectral-window estimates."""
from itertools import combinations
from pathlib import Path
import runpy

import sympy as sp


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    packet = Path(__file__).resolve().parent
    pf = runpy.run_path(str(packet / "continuation40/axial/check_retained_density_reduction.py"))["pf"]
    gamma, chir, spin_j = runpy.run_path(str(packet / "verify_overlap.py"))["spin_matrices"]()
    charge = sp.kronecker_product(spin_j.inv() * chir, sp.eye(2))
    fine_charge = sp.diag(charge, charge)
    rotation = sp.kronecker_product(gamma[3], sp.Matrix([[0, 1], [-1, 0]]))
    first = (sp.eye(8) + sp.Rational(4, 3) * rotation).inv()
    second = (sp.eye(8) + sp.Rational(3, 4) * rotation).inv()
    assert first.H * first == sp.Rational(9, 25) * sp.eye(8)
    assert second.H * second == sp.Rational(16, 25) * sp.eye(8)

    # b=3, M=1. The physical filter is 1/5 at |z|=3/5 and 0 at 4/5 or 1.
    block = sp.Integer(3)
    contact = (1 - 1 / block) / 2
    mix = (3 * sp.eye(8)).row_join(4 * sp.eye(8)) / 5
    invisible = sp.zeros(8).row_join(sp.eye(8))
    zero_projection = sp.diag(1, 1, 1, 1, 0, 0, 0, 0)
    cases = [
        (first, sp.eye(8) / 5, mix),
        (sp.eye(8) - zero_projection, zero_projection, mix),
        (sp.eye(8) - zero_projection, zero_projection, invisible),
    ]
    words = [(), *combinations(range(8), 2), (0, 1, 2, 3),
             (0, 2, 4, 7), (0, 2, 3, 4, 6, 7), tuple(range(8))]
    checks = 0
    for first_block, first_filter, rows in cases:
        fine = sp.diag(first_block, second)
        window = sp.diag(first_filter, sp.zeros(8))
        assert rows * rows.T == sp.eye(8)
        assert (fine_charge * fine).T == -fine_charge * fine
        assert window.T * fine_charge == fine_charge * window
        inverse = sp.diag(first_block.pinv(), second.inv())
        high = rows * (sp.eye(16) - window**2) * inverse * fine_charge.inv() * rows.T / block
        assert high.T == -high and (sp.eye(8) - high.H * high).is_positive_semidefinite
        fine_action = fine_charge * fine

        def coefficient(mean_rows, pairing, indices):
            active = mean_rows[list(indices), :] / sp.sqrt(block)
            matrix = fine_action.row_join(active.T).col_join(
                (-active).row_join(pairing.extract(indices, indices)))
            return pf(matrix)

        noise = contact * charge.inv()
        for indices in words:
            original = coefficient(rows, noise, indices)
            contracted = coefficient(rows * window, noise + high, indices)
            assert original == contracted
            if first_block.rank() == 4 and len(indices) <= 4:
                assert original == coefficient(rows * window, noise, indices)
            checks += 1

        tilted = []
        for filt in (sp.eye(16), window):
            perturbed = fine + filt * rows.T * rows * filt / (block * contact)
            density = contact**4 * pf(fine_charge * perturbed)
            assert density == coefficient(rows * filt, noise, tuple(range(8)))
            tilted.append(density)

            kernel = sp.diag(sp.eye(8) - first_block * first_block.pinv(), sp.zeros(8))
            image_gram = rows * kernel * rows.T
            if image_gram.rank() < kernel.rank():
                assert density == 0
                continue
            # In these models the terminal kernel image is a coordinate subspace.
            support = [i for i in range(8) if image_gram[i, i] != 0]
            rest = [i for i in range(8) if i not in support]
            assert image_gram == sp.diag(*image_gram.diagonal())
            square_product = (sp.Rational(4, 5)**8 *
                              (sp.Rational(3, 5)**8 if first_block == first else 1))
            compressed = contact * sp.eye(8) + rows * filt**2 * inverse * rows.T / block
            residue_squared = (square_product * image_gram.extract(support, support).det()
                               * abs(compressed.extract(rest, rest).det()) / block**len(support))
            assert density >= 0 and density**2 == residue_squared
        assert tilted[0] / 4**4 <= tilted[1] <= tilted[0] * 4**4
        # Recover the exact degree-four polynomial from five independent
        # full Pfaffians, including cases where its vacuum coefficient vanishes.
        x = sp.Symbol("x", real=True)
        values = []
        for value in (sp.Integer(0), sp.Rational(1, 5), sp.Rational(1, 3),
                      sp.Rational(1, 2), sp.Rational(4, 5)):
            shifted = fine + value * rows.T * rows / (1 - value)
            values.append((value, (1 - value)**4 * pf(fine_charge * shifted)))
        polynomial = sp.Poly(sp.interpolate(values, x), x)
        assert polynomial.nth(1) == 0 and polynomial.nth(3) == 0
        assert all(value >= 0 for value in polynomial.all_coeffs())
        if kernel.rank() == 0:
            skew = rows * (inverse - sp.eye(16)) * rows.T
            expected = pf(fine_action) * sp.trace(skew.H * skew) / 4
        elif image_gram.rank() == 4:
            expected = sp.sqrt(square_product * image_gram.extract(support, support).det())
        else:
            expected = 0
        assert polynomial.nth(2) == expected
        physical = sp.Rational(2, block + 1)
        assert polynomial.eval(physical) * ((1 + 1 / block) / 2)**4 == tilted[0]
    # At spatial momentum zero each spin eigenvalue sees a cyclic shift.
    # Its corner entry is the full transported phase across the cell.
    phase = (3 + 4 * sp.I) / 5
    for width in (3, 9, 27):
        shift = sp.zeros(width)
        for i in range(width - 1):
            shift[i, i + 1] = 1
        shift[-1, 0] = phase
        for step, boundary in ((shift, phase), (shift.H, sp.conjugate(phase))):
            skew = 2 * (sp.eye(width) - step).inv() - sp.eye(width)
            # One factor 1/width from the two normalized rows, one from
            # the physical mean-source dilation.
            compressed = sum(skew) / width**2
            assert sp.simplify(compressed - (1 + boundary) / (1 - boundary)) == 0
    print("Six exact all-alias thermal compressions passed at widths 3, 9 and 27.")
    print(f"{checks} exact bordered-Pfaffian word comparisons passed on three models.")
    print("Three exact quartic polynomials and their normalized quadratic responses passed.")
    print("High-mode norm, visible/invisible zero-mode residues and both top-density bounds passed.")


if __name__ == "__main__":
    main()
