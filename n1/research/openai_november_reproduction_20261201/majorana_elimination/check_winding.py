"""Check deck-character intervals on all six origin-zero histories."""
from fractions import Fraction
import hashlib
from itertools import product
import json
import lzma
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
read = runpy.run_path(str(here / "check_matched_seams.py"))["read"]


def load_archive(filename, digest):
    data = (here / filename).read_bytes()
    assert hashlib.sha256(data).hexdigest() == digest
    return json.loads(lzma.decompress(data))


def main():
    histories = load_archive("spatial_masks36.json.xz",
                             "04e8474413c2c114dc493e4cbd162270e78ff8a8e088f99dcad0ad15d85f8fff")
    histories += load_archive("spatial_masks_additional.json.xz",
                              "acb8ec6cb4cba610e735cf72a712a560f247f220735e775e4c82746ae330b9d4")
    baseline = load_archive("matched_seams.json.xz",
                            "6ee9fb84c389621bf20fb3102030c4c77d5c0b7adcd5c3080fbc86d42604ffe4")
    expected = [(152,184,34),(199,137,35),(193,143,37),(204,132,38),(173,163,35),(181,155,35)]
    assert len(histories) == len(baseline) == len(expected)
    for key, item, original, counts in zip(product((36,45,48),(0,1)), histories, baseline, expected):
        assert (item["N"],item["hot"]) == (original["N"],original["hot"]) == key
        records = {int(k):v for k,v in item["profile"].items()}
        assert set(records) == {3,5,7,9,11,13}
        records.update({1:original["thermal"],15:original["all_ap"]})
        header, _ = read(original["thermal"],*key)
        sectors = {}
        for mask, record in records.items():
            checked_header, sectors[mask >> 1] = read(record,*key)
            assert checked_header == header
        positive = negative = 0
        for sheet in range(8):
            for reading in sectors[0]:
                low = high = Fraction(0)
                for spin, values in sectors.items():
                    a,b = values[reading]
                    if (sheet & spin).bit_count() % 2:
                        a,b = -b,-a
                    low += a/8
                    high += b/8
                if sheet:
                    assert max(low,-high) > Fraction(1,2**counts[2])
                    positive += low > 0
                    negative += high < 0
                elif key == (36,0):
                    assert max(low,-high) > Fraction(1,2**34)
        assert (positive,negative) == counts[:2] and positive+negative == 7*48
        print(*key, positive, negative, "minimum magnitude exceeds 2^-"+str(counts[2]))
    print("2016 nontrivial real sheet intervals exclude zero")


if __name__ == "__main__":
    main()
