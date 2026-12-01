"""Check the deck-character transform of the 36^4 cold origin-zero readouts."""
from fractions import Fraction
import hashlib
import json
import lzma
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
read = runpy.run_path(str(here / "check_matched_seams.py"))["read"]


def main():
    archive = (here / "spatial_masks36.json.xz").read_bytes()
    assert hashlib.sha256(archive).hexdigest() == "04e8474413c2c114dc493e4cbd162270e78ff8a8e088f99dcad0ad15d85f8fff"
    (item,) = json.loads(lzma.decompress(archive))
    assert (item["N"],item["hot"]) == (36,0)
    records = {int(k):v for k,v in item["profile"].items()}
    baseline = json.loads(lzma.decompress((here / "matched_seams.json.xz").read_bytes()))
    original = next(r for r in baseline if (r["N"],r["hot"]) == (36,0))
    records.update({1:original["thermal"],15:original["all_ap"]})
    assert set(records) == set(range(1,16,2))
    sectors = {}
    header, _ = read(original["thermal"],36,0)
    for mask, record in records.items():
        check, sectors[mask>>1] = read(record,36,0)
        assert check == header
    for sheet in range(8):
        positive = negative = 0
        for key in sectors[0]:
            lo = hi = Fraction(0)
            for spin, values in sectors.items():
                a,b = values[key]
                if (sheet & spin).bit_count() % 2:
                    a,b = -b,-a
                lo += a/8
                hi += b/8
            assert max(lo,-hi) > Fraction(1,2**34)
            positive += lo > 0
            negative += hi < 0
        assert positive+negative == 48
        print(sheet, positive, negative)


if __name__ == "__main__":
    main()
