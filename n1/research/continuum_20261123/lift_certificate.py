"""Exact constants and cocycle orientation in the SU(2)-lift argument."""

from itertools import product
import json

from sympy import Matrix, Rational, eye, symbols, zeros


def rotation(axis, tangent_half_angle):
    # Rodrigues rotation with rational sine and cosine.
    t = Rational(tangent_half_angle)
    sine, cosine = 2*t/(1+t*t), (1-t*t)/(1+t*t)
    vector = eye(3)[:, axis]
    cross = Matrix.hstack(*(vector.cross(eye(3)[:, j]) for j in range(3)))
    result = cosine*eye(3)+(1-cosine)*vector*vector.T+sine*cross
    assert result.T*result == eye(3) and result.det() == 1
    return result


def check_cocycle_orientation():
    fundamental_adjoint_frames = [eye(3), rotation(0, Rational(1, 3)),
                                  rotation(1, Rational(2, 5))*rotation(2, Rational(1, 4))]
    native_frames = [rotation(i, Rational(1, 20))*frame
                     for i, frame in enumerate(fundamental_adjoint_frames)]
    weights = [Rational(1, 6), Rational(1, 3), Rational(1, 2)]
    fundamental_transitions = [[left.T*right for right in fundamental_adjoint_frames]
                               for left in fundamental_adjoint_frames]
    native_transitions = [[left.T*right for right in native_frames]
                          for left in native_frames]
    assert fundamental_transitions[0][1]*fundamental_transitions[0][2] != (
        fundamental_transitions[0][2]*fundamental_transitions[0][1])
    for i, j, k in product(range(3), repeat=3):
        assert fundamental_transitions[i][j]*fundamental_transitions[j][k] == (
            fundamental_transitions[i][k])
        assert native_transitions[i][j]*native_transitions[j][k] == native_transitions[i][k]
    maps = [sum((weights[j]*native_transitions[i][j]*fundamental_transitions[i][j].T
                 for j in range(3)), zeros(3)) for i in range(3)]
    for i, k in product(range(3), repeat=2):
        assert maps[i]*fundamental_transitions[i][k] == native_transitions[i][k]*maps[k]
        assert fundamental_transitions[i][k].T*(maps[i].T*maps[i])*fundamental_transitions[i][k] == (
            maps[k].T*maps[k])
    assert all(matrix.det() > 0 for matrix in maps)
    return {"noncommuting_cocycle_triples_checked": 27,
            "intertwiner_and_Gram_overlap_checks": 9,
            "weighted_maps_have_positive_determinant": True}


def check_constants():
    delta = Rational(1, 200000)
    fundamental_polar = 2*54
    adjoint_polar = 2*2*54
    fundamental_defect = 630+3*fundamental_polar
    adjoint_defect = 2*630+3*adjoint_polar
    assert fundamental_defect == 954
    assert adjoint_defect == 1908
    assert adjoint_defect*delta < Rational(1, 32)
    assert 4*adjoint_defect*delta < Rational(1, 8)
    assert 108*delta < 1
    exact_subspace_error = adjoint_defect*delta/(Rational(1, 2)-adjoint_defect*delta)
    assert exact_subspace_error <= 4*adjoint_defect*delta
    frame_error = symbols("e", nonnegative=True)
    polynomial = ((1+3*frame_error)**2*(1-frame_error)-(1+frame_error)**2).expand()
    assert polynomial == (frame_error*(3+2*frame_error-9*frame_error**2)).expand()
    assert 3-9*Rational(1, 8)**2 > 0
    fundamental_transition = 25*fundamental_defect
    adjoint_transition = 25*adjoint_defect
    short_comparison = adjoint_polar+2*fundamental_polar
    cocycle_comparison = adjoint_transition+short_comparison+2*fundamental_transition
    assert cocycle_comparison == 95832
    error = cocycle_comparison*delta
    assert error == Rational(11979, 25000) < Rational(1, 2)
    return {
        "fundamental_plaquette_bound": str(delta),
        "fundamental_approximate_cocycle_coefficient": fundamental_defect,
        "adjoint_approximate_cocycle_coefficient": adjoint_defect,
        "fundamental_transition_error_coefficient": fundamental_transition,
        "adjoint_transition_error_coefficient": adjoint_transition,
        "actual_cocycle_comparison_coefficient": cocycle_comparison,
        "actual_cocycle_comparison_bound": str(error),
        "intertwiner_minimum_singular_value_bound": str(1-error),
        "Gram_lower_bound": str((1-error)**2),
    }


if __name__ == "__main__":
    print(json.dumps({"constants": check_constants(),
                      "cocycle_orientation": check_cocycle_orientation(),
                      "scope": "Exact algebra accompanying the analytic bundle proof; no continuum existence claim."},
                     indent=2, sort_keys=True))
