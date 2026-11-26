"""Certify the two orientations on one temporal-link fiber at each deep mass."""

from fractions import Fraction
from pathlib import Path
import json
import tempfile

from certify_full_link import archived_field
from certify_inertia import build_lib, orient


def verify(directory):
    with tempfile.TemporaryDirectory() as scratch:
        lib = build_lib(Path(scratch) / "product_bound.so")
        for info in json.loads((directory / "verified-fields.json").read_text()):
            p = archived_field(directory, info["seed"], info["field_sha256"])
            site = {810019: 830, 810011: 576}[info["seed"]]
            for prefix, sign in ((site, 1), (site + 1, -1)):
                field = p.copy()
                field[prefix:, 0] = [1, 0, 0, 0]
                for shift in (
                    Fraction(1, 4096),
                    Fraction(1, 16384),
                    Fraction(1, 32768),
                ):
                    cert = orient(field, 6, Fraction(info["mass"]), 25, shift, lib)
                    if cert["certified"]:
                        assert cert["sign"] == sign
                        print(
                            json.dumps(
                                dict(
                                    seed=info["seed"],
                                    site=site,
                                    temporal_prefix=prefix,
                                    certificate=cert,
                                ),
                                allow_nan=False,
                            ),
                            flush=True,
                        )
                        break
                else:
                    raise ArithmeticError(f"Unresolved inertia for prefix {prefix}")


if __name__ == "__main__":
    verify(Path(__file__).resolve().parents[1])
