"""Test the actual endpoint weights at the poles of their base mass."""

from fractions import Fraction
from pathlib import Path
import json
from check_resultants import polynomials


def check(base_mass, direction, prime):
    base, _, _, _ = polynomials(base_mass, direction, prime)
    for step in (-1, 1):
        mass = base_mass + Fraction(step, 5184)
        endpoint, cofactors, shift, unit = polynomials(mass, direction, prime)
        values = [
            int(base.resultant(numerator)) % prime
            for numerator in (endpoint, *cofactors)
        ]
        if not all(values):
            raise ArithmeticError(
                f"Prime {prime} missing a witness for channels {[i for i, v in enumerate(values) if not v]}"
            )
        assert len(values) == 19
        yield dict(
            prime=prime,
            base=str(base_mass),
            endpoint=str(mass),
            direction=direction,
            grid_shift=shift,
            grid_root=unit,
            sign_resultant=values[0],
            ward_resultants=values[1:],
        )


if __name__ == "__main__":
    receipt = [
        json.loads(line)
        for line in Path(__file__).with_name("endpoints.jsonl").read_text().splitlines()
    ]
    assert len(receipt) == 16
    for index, (base, direction) in enumerate(
        (base, direction)
        for base in (Fraction(-3, 4), Fraction(-7, 8))
        for direction in range(4)
    ):
        pair = receipt[2 * index : 2 * index + 2]
        prime = pair[0]["prime"]
        assert prime in (12289, 7681)
        assert list(check(base, direction, prime)) == pair
        print(base, direction, prime, "38 verified reweighting resultants", flush=True)
