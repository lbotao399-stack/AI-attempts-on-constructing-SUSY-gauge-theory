"""Recover an enlarged mass interval for both negative temporal-link cylinders."""

import argparse, json
from fractions import Fraction
from pathlib import Path
import tempfile

HERE = Path(__file__).resolve().parent
from certify_full_link import archived_field
from certify_inertia import build_lib, orient


def run(directory):
    reports = []
    with tempfile.TemporaryDirectory() as tmp:
        lib = build_lib(Path(tmp) / "product_bound.so")
        for info in json.loads((directory / "verified-fields.json").read_text()):
            field = archived_field(directory, info["seed"], info["field_sha256"])
            cert = orient(field, 6, Fraction(info["mass"]), 25, Fraction(1, 32), lib)
            assert (
                cert["certified"]
                and cert["sign"] == -1
                and cert["negative"] == info["negative"]
            )
            assert Fraction(cert["margin"]) > Fraction(31, 1000)
            reports.append(dict(seed=info["seed"], certificate=cert))
            print(json.dumps(reports[-1], allow_nan=False), flush=True)
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=HERE.parent)
    run(parser.parse_args().directory)
