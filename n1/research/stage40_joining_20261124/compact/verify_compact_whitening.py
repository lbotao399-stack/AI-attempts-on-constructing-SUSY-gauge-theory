#!/usr/bin/env python3
"""Exact full two-link compact-change and Cayley-pole certificate.

Human operator: Li Botao. AI author: ChatGPT, GPT-6 Astra Pro,
coordinating agent. No numerical floating-point approximations are used.
This program verifies the finite identities named in the companion note;
it does not certify an all-volume Wilson construction.
"""

import json
from pathlib import Path

import sympy as sp


def exact_zero(value):
    value = sp.factor(sp.cancel(sp.trigsimp(value)))
    if value != 0:
        raise AssertionError(value)
    return "0"


def matrix_zero(matrix):
    return [[exact_zero(matrix[i, j]) for j in range(matrix.cols)]
            for i in range(matrix.rows)]


def radial(q, scale):
    den = 1 + scale**2 + (1 - scale**2) * q[0]
    return sp.Matrix([
        (1 - scale**2 + (1 + scale**2) * q[0]) / den,
        *(2 * scale * v / den for v in q[1:]),
    ])


def main():
    q0, q1, q2, q3 = sp.symbols("q0 q1 q2 q3", real=True)
    scale = sp.symbols("s", positive=True)
    q = sp.Matrix([q0, q1, q2, q3])
    transformed = radial(q, scale)
    den = 1 + scale**2 + (1 - scale**2) * q0
    sphere_identity = exact_zero(
        (transformed.dot(transformed) - 1) * den**2
        - 4 * scale**2 * (q.dot(q) - 1)
    )
    inverse = matrix_zero(radial(transformed, 1 / scale) - q)

    u1, u2, u3 = sp.symbols("u1 u2 u3", real=True)
    u = sp.Matrix([u1, u2, u3])
    squared = u.dot(u)
    q_stereo = (1 - squared) / (1 + squared)
    jacobian = scale**3 * (2 / (1 + scale**2 + (1-scale**2)*q_stereo))**3
    density_ratio = scale**3 * (1+squared)**3 / (1+scale**2*squared)**3
    haar_ratio = exact_zero(jacobian-density_ratio)
    r = sp.symbols("r", nonnegative=True)
    radial_integral = sp.integrate(r**2/(1+r**2)**3, (r, 0, sp.oo))
    haar_normalization = exact_zero(16*radial_integral/sp.pi-1)
    center_scale_values = {
        "identity": str(sp.factor(jacobian.subs({u1:0,u2:0,u3:0}))),
        "minus_identity": str(scale**-3),
    }

    # Right quaternion multiplication keeps all four quaternion coordinates.
    # Its restriction to the unit three-sphere is the full Haar translation.
    c, w1, w2, w3 = sp.symbols("c w1 w2 w3", real=True)
    right = sp.Matrix([
        [c, -w1, -w2, -w3],
        [w1, c, w3, -w2],
        [w2, -w3, c, w1],
        [w3, w2, -w1, c],
    ])
    unit_square = c**2+w1**2+w2**2+w3**2
    quaternion_orthogonality = matrix_zero(right.T*right-unit_square*sp.eye(4))
    quaternion_determinant = exact_zero(right.det()-unit_square**2)

    upper = sp.Matrix([[1, sp.sqrt(2)-1], [0, 1]])
    lower = sp.Matrix([[1, 0], [-1/sp.sqrt(2), 1]])
    rotation = upper*lower*upper
    rotation_target = sp.Matrix([[1,1],[-1,1]])/sp.sqrt(2)
    rotation_residual = matrix_zero(rotation-rotation_target)
    full_rotation = sp.kronecker_product(rotation, sp.eye(3))
    rotation_orthogonality = matrix_zero(full_rotation.T*full_rotation-sp.eye(6))

    # Complete six-dimensional Hessian of the stated compact scalar control.
    hessian = sp.kronecker_product(sp.Matrix([[3,1],[1,3]]), sp.eye(3))
    scaling = sp.kronecker_product(sp.diag(1/sp.sqrt(2), sp.Rational(1,2)), sp.eye(3))
    tangent = full_rotation*scaling
    hessian_residual = matrix_zero(tangent.T*hessian*tangent-sp.eye(6))
    tangent_determinant = sp.factor(tangent.det())
    gaussian_density_match = exact_zero(tangent_determinant**2*hessian.det()-1)

    center_values = []
    for first in (1, -1):
        for second in (1, -1):
            total = sp.Integer(1)
            for sign, svalue in ((first, 1/sp.sqrt(2)), (second, sp.Rational(1,2))):
                image = radial(sp.Matrix([sign,0,0,0]), svalue)
                matrix_zero(image-sp.Matrix([sign,0,0,0]))
                total *= svalue**3*(2/(1+svalue**2+(1-svalue**2)*sign))**3
            center_values.append({"input_centers":[first,second],
                                  "exact_Haar_Jacobian":str(sp.simplify(total))})
    expected = [sp.sqrt(2)/32, 2*sp.sqrt(2), sp.sqrt(2)/4, 16*sp.sqrt(2)]
    for value, target in zip(center_values, expected):
        exact_zero(sp.sympify(value["exact_Haar_Jacobian"])-target)

    # The complete two-link tangent is retained in the pole control.
    epsilon, g = sp.symbols("epsilon g", positive=True, real=True)
    mixing = sp.kronecker_product(sp.Matrix([[1,sp.I*epsilon],[sp.I*epsilon,1]]), sp.eye(3))
    square = mixing.T*mixing
    hermitian = (square+square.conjugate().T)/2
    accretivity = matrix_zero(hermitian-(1-epsilon**2)*sp.eye(6))
    distance = matrix_zero((mixing-sp.eye(6)).conjugate().T*(mixing-sp.eye(6))-epsilon**2*sp.eye(6))
    field = sp.Matrix([0,0,0,4/(g*epsilon),0,0])
    output = mixing*field
    pole = exact_zero(1+g**2*sum(v**2 for v in output[:3])/16)
    second_denominator = sp.factor(1+g**2*sum(v**2 for v in output[3:])/16)

    certificate = {
        "input_commit":"3a1ef24ce9aa14136449c3935b159c9be1332f9c",
        "arithmetic":"exact symbolic rational functions and algebraic numbers",
        "scope":"complete two compact links, full six-dimensional tangent; no full Wilson closure",
        "radial_sphere_identity":sphere_identity,
        "radial_inverse_residual":inverse,
        "Haar_radial_integral":str(radial_integral),
        "Haar_normalization_residual":haar_normalization,
        "Haar_density_ratio_residual":haar_ratio,
        "single_link_center_Jacobians":center_scale_values,
        "quaternion_orthogonality_residual":quaternion_orthogonality,
        "quaternion_determinant_residual":quaternion_determinant,
        "three_shear_rotation_residual":rotation_residual,
        "full_rotation_orthogonality_residual":rotation_orthogonality,
        "full_Hessian":[[str(v) for v in row] for row in hessian.tolist()],
        "full_tangent":[[str(sp.simplify(v)) for v in row] for row in tangent.tolist()],
        "all_36_whitened_Hessian_residuals":hessian_residual,
        "full_tangent_determinant":str(tangent_determinant),
        "Gaussian_density_match_residual":gaussian_density_match,
        "all_center_pairs":center_values,
        "Cayley_accretivity_residual":accretivity,
        "Cayley_distance_residual":distance,
        "Cayley_full_output":[str(v) for v in output],
        "Cayley_first_denominator":pole,
        "Cayley_second_denominator":str(second_denominator),
        "Cayley_parameter_domain":"g>0 and 0<epsilon<1",
        "complete_identities_pass":True,
    }
    path = Path(__file__).with_name("compact_whitening_certificate.json")
    path.write_text(json.dumps(certificate, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({"passed":True,"Hessian_entries":36,
                      "complete_center_pairs":4,"Cayley_denominator":pole,
                      "certificate":str(path.name)}))


if __name__ == "__main__":
    main()
