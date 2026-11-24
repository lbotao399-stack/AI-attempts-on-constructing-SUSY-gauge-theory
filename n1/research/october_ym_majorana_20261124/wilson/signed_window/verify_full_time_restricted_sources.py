"""Exact restricted-source transfer identities on a signed three-slice model."""

from itertools import permutations, product

import sympy as sp


def trace_product(matrices):
    result = sp.eye(matrices[0].rows)
    for matrix in matrices:
        result *= matrix
    return sp.trace(result)


def run():
    transfer = sp.Matrix([[10, 1, 5], [1, 10, -5], [5, -5, 10]])
    times = 3
    assert [transfer[:i, :i].det() for i in range(1, 4)] == [10, 99, 440]
    partition = sp.trace(transfer**times)
    identity = sp.eye(2)
    rotations = [
        identity, sp.Matrix([[0, -1], [1, 0]]),
        sp.Matrix([[sp.Rational(3, 5), sp.Rational(4, 5)],
                   [-sp.Rational(4, 5), sp.Rational(3, 5)]]),
    ]
    signs = sp.diag(1, -1)
    # Each source is a norm-one, state-dependent two-dimensional operator.
    sources = [
        [rotations[(t + j) % 3] * signs**((t * j) % 2) for j in range(3)]
        for t in range(times)
    ]
    for one_time in sources:
        for matrix in one_time:
            assert matrix.T * matrix == identity

    event_weights = [
        [sp.diag(1, sp.Rational(9, 25), 0), sp.diag(0, sp.Rational(16, 25), 1)],
        [sp.diag(0, 1, sp.Rational(16, 25)), sp.diag(1, 0, sp.Rational(9, 25))],
        [sp.diag(sp.Rational(16, 25), 0, 1), sp.diag(sp.Rational(9, 25), 1, 0)],
    ]
    transfer_with_fiber = sp.kronecker_product(transfer, identity)

    def original_history(states, extra_factors):
        # Ordinary normalized trace in the unchanged physical Fock fiber.
        weight = sp.prod(transfer[states[t], states[(t + 1) % times]] for t in range(times))
        fiber = trace_product([sources[t][states[t]] for t in range(times)]) / 2
        return weight * fiber * sp.prod(extra_factors[t][states[t], states[t]]
                                       for t in range(times))

    total_variation = 0
    for label in range(2):
        weights = [event_weights[t][label] for t in range(times)]
        marginals = [sp.trace(w * transfer**times) for w in weights]
        moments = []
        for w, marginal in zip(weights, marginals):
            root = w.applyfunc(sp.sqrt)
            restricted = root * transfer * root
            moment = sp.trace(restricted**times)
            assert 0 <= moment <= marginal
            moments.append(moment)
        lifted = [sp.diag(*[weights[t][j, j] * sources[t][j] for j in range(3)])
                  * transfer_with_fiber for t in range(times)]
        numerator = sum(original_history(states, weights)
                        for states in product(range(3), repeat=times))
        assert numerator == trace_product(lifted) / 2
        assert abs(numerator)**times <= sp.prod(moments) <= sp.prod(marginals)
        total_variation += abs(numerator)
    assert total_variation <= partition

    for states in permutations(range(3)):
        assert sp.prod(transfer[states[t], states[(t + 1) % times]]
                       for t in range(times)) == -25

    # Spectator matrices and physical source matrices need not commute.
    spectator = [[signs**((t + j) % 2) * rotations[(2*t+j) % 3]
                  for j in range(3)] for t in range(times)]
    lifted = [
        sp.diag(*[sp.kronecker_product(sources[t][j], spectator[t][j]) for j in range(3)])
        * sp.kronecker_product(transfer, sp.eye(4)) for t in range(times)
    ]
    unrestricted = [sp.eye(3)] * times
    scalar = sum(original_history(states, unrestricted)
                 * trace_product([spectator[t][states[t]] for t in range(times)]) / 2
                 for states in product(range(3), repeat=times))
    assert scalar == trace_product(lifted) / 4
    assert abs(scalar) <= partition
    print(f"PASS: six negative ordered histories, Z={partition}, restricted variation "
          f"{total_variation}, normalized matrix-source numerator {scalar}.")


if __name__ == "__main__":
    run()
