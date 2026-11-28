#!/usr/bin/env python3
"""Distinct exact full-Fock review fixture; not a physical lattice calculation.

Author: ChatGPT GPT-6 Astra Pro, /root/acceptance_audit, for Li Botao.
All four states and all four linear canonical operators are retained.
The fixture checks the complete mixed square-root derivative, the
coefficient-row anti-representation sign, and the absence of a central term.
No new primary scientific check group is claimed.
"""
import json
from pathlib import Path
import sympy as s


def annihilator(mode):
    out = s.zeros(4)
    for state in range(4):
        if state & (1 << mode):
            out[state ^ (1 << mode), state] = (-1) ** (
                (state & ((1 << mode) - 1)).bit_count()
            )
    return out


def simplify_matrix(matrix):
    return matrix.applyfunc(s.factor)


def linear_matrix(operators, column):
    result = s.zeros(4)
    for i, op in enumerate(operators):
        for j, generator in enumerate(column):
            result[i, j] = s.factor(s.trace(generator.T * op) / 2)
        residual = op - sum(
            (result[i, j] * column[j] for j in range(4)), s.zeros(4)
        )
        assert simplify_matrix(residual) == s.zeros(4)
    return result


def main():
    mass = s.symbols("mass", positive=True)
    c0, c1 = annihilator(0), annihilator(1)
    column = [c0, c1, c0.T, c1.T]
    number0, number1 = c0.T * c0, c1.T * c1
    tangent = c0.T * c1 + c1.T * c0 + c0.T * c1.T + c1 * c0
    assert tangent.T == tangent
    # F(q,m)=exp(q*tangent) F(0,m) exp(q*tangent), at q=0.
    # Its positive square root at q=0 has the following exact diagonal.
    root = s.diag(1, mass + 2, mass + 3, (mass + 2) * (mass + 3))
    density = root ** 2
    inverse = density.inv()
    density_gauge = tangent * density + density * tangent
    root_gauge = s.zeros(4)
    for i in range(4):
        for j in range(4):
            root_gauge[i, j] = s.factor(
                density_gauge[i, j] / (root[i, i] + root[j, j])
            )
    assert simplify_matrix(root * root_gauge + root_gauge * root - density_gauge) == s.zeros(4)
    connection = simplify_matrix(root.inv() * root_gauge - root_gauge * root.inv())
    response = simplify_matrix(connection.diff(mass))
    assert simplify_matrix(connection.T + connection) == s.zeros(4)
    assert simplify_matrix(response.T + response) == s.zeros(4)
    assert s.trace(connection) == 0
    assert s.trace(response) == 0

    nambu = linear_matrix([density * op * inverse for op in column], column)
    nambu_gauge = linear_matrix([
        density_gauge * op * inverse - density * op * inverse * density_gauge * inverse
        for op in column
    ], column)
    nambu_root = s.diag(*[s.sqrt(nambu[i, i]) for i in range(4)])
    nambu_root_gauge = s.zeros(4)
    for i in range(4):
        for j in range(4):
            nambu_root_gauge[i, j] = s.factor(
                nambu_gauge[i, j] / (nambu_root[i, i] + nambu_root[j, j])
            )
    nambu_connection = simplify_matrix(
        nambu_root_gauge * nambu_root.inv()
        - nambu_root.inv() * nambu_root_gauge
    )
    actual_connection = linear_matrix(
        [connection * op - op * connection for op in column], column
    )
    actual_response = linear_matrix(
        [response * op - op * response for op in column], column
    )
    assert simplify_matrix(nambu_connection - actual_connection) == s.zeros(4)
    assert simplify_matrix(nambu_connection.diff(mass) - actual_response) == s.zeros(4)

    # Independent mixed Sylvester response, including both noncommuting terms.
    root_mass = root.diff(mass)
    root_gauge_mass = root_gauge.diff(mass)
    assert simplify_matrix(
        root * root_gauge_mass + root_gauge_mass * root
        + root_mass * root_gauge + root_gauge * root_mass
        - density_gauge.diff(mass)
    ) == s.zeros(4)
    # At mass=1 all entries are rational; retain the entire four-state operator.
    response_at_one = simplify_matrix(response.subs(mass, 1))
    nambu_at_one = simplify_matrix(actual_response.subs(mass, 1))
    fock_singular = list((response_at_one.T * response_at_one).eigenvals())
    nambu_eigen = (nambu_at_one.T * nambu_at_one).eigenvals()
    fock_norm = s.sqrt(max(fock_singular))
    nambu_trace_norm = sum(s.sqrt(value) * multiplicity for value, multiplicity in nambu_eigen.items())
    assert s.factor(4 * fock_norm - nambu_trace_norm) == 0
    for source in [root.inv() * c0 * root, root.inv() * c1 * root]:
        assert simplify_matrix((source * connection).diff(mass) - source.diff(mass) * connection - source * response) == s.zeros(4)
    for source in [root * c0.T * root.inv(), root * c1.T * root.inv()]:
        assert simplify_matrix((connection * source).diff(mass) - response * source - connection * source.diff(mass)) == s.zeros(4)
    result = {
        "status": "passed",
        "scope": "Auxiliary exact complete four-state Fock algebra; not the physical lattice integral or a uniform estimate",
        "author": "ChatGPT GPT-6 Astra Pro /root/acceptance_audit",
        "retained_fock_states": 4,
        "retained_linear_canonical_operators": 4,
        "mass_one_connection_response_norm": str(fock_norm),
        "mass_one_complete_nambu_trace_norm": str(nambu_trace_norm),
        "central_scalar_response": "0",
        "checks": [
            "Complete square-root Sylvester derivative",
            "Mixed mass-gauge Sylvester derivative",
            "Exact coefficient-row anti-representation sign",
            "Full centered anti-self-adjoint quadratic reconstruction",
            "Both complete coherent source product orders",
        ],
        "new_primary_scientific_groups": 0,
    }
    target = Path(__file__).with_name("independent_connection_mass_algebra.json")
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
