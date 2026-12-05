"""Exact Grassmann deletion on four-site algebra fixtures in the donor spin basis."""
from pathlib import Path
from runpy import run_path

import sympy as sp


def restrict(matrix, indices):
    return matrix.extract(indices, indices)


def main():
    controls = run_path(str(Path(__file__).with_name("check_local_mass_spurion.py")))
    pfaffian = controls["exact_pfaffian"]
    _, chir, spinj = controls["literal_overlap"].spin_matrices()
    charge = sp.kronecker_product(spinj.inv() * chir, sp.eye(3))
    assert pfaffian(charge) == -1
    q = sp.Matrix([[3, 4, 0, 0], [0, 0, 4, 3]]) / 5
    k = sp.Matrix([[1, 0, 0, 0]]) / sp.sqrt(7)
    rows = q.col_join(k)
    projections = (sp.Matrix([4, -3, 0, 0])/5, sp.Matrix([1, 0, 0, 0]))
    fine = list(range(48))
    auxiliary = list(range(24, 36))
    count = 0
    for null_vector in projections:
        kernel = sp.eye(4) - null_vector * null_vector.T
        for mass in (sp.S.Zero, sp.Rational(1, 11)):
            physical = mass * sp.eye(4) + (1 - mass) * kernel
            lift = physical + rows.T * rows
            residual = sp.eye(3) - rows * lift.inv() * rows.T
            assert sp.cancel(lift.det() * residual.det() - physical.det()) == 0
            assert residual.is_positive_semidefinite and (sp.eye(3) - residual).is_positive_semidefinite
            assert lift.is_positive_definite
            # The site charge contributes (-1)^4. Each site determinant has
            # power 12/2 in the fine Pfaffian. The auxiliary site has sign -1.
            prefactor = lift.det()**6 / pfaffian(charge)
            # Original block width three, t=1 and c=1/3. In both expressions
            # we first use the row argument z=sqrt(3)*chi, then restore chi.
            original = (physical + q.T*q).row_join(-q.T).col_join(
                (-q).row_join(sp.eye(2)))
            original_skew = sp.kronecker_product(original, charge)
            residual_skew = sp.kronecker_product(residual, charge)
            for chosen in ([], [0, 3], [0, 3, 12, 15]):
                left = pfaffian(restrict(original_skew, fine + [48+i for i in chosen]))
                right = prefactor * pfaffian(restrict(residual_skew, chosen + auxiliary))
                source_scale = sp.Rational(1, 3)**(12 - len(chosen)//2)
                assert sp.simplify(source_scale*(left-right)) == 0
                count += 1
    print(f"{count} exact signed full-spin/colour coefficients, including singular lifts and odd auxiliary-site orientation: pass")


if __name__ == "__main__":
    main()
