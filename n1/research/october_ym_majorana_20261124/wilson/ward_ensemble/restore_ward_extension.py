"""Reassemble the two balanced checkpoints from the original records and saved increments."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import zlib


def restore(label, destination):
    directory = Path(__file__).resolve().parent
    if label == "primary":
        original = "ward-a8-four-origin-4096.rows.gz"
        increment = "primary-4096-5120.delta.gz"
        seeds = set(range(720000, 720064))
        first, last = 4096, 5120
        expected = "d995d270dcc775f3936c615b76241cda727be0990b97c6c46a42810f59bb839d"
    else:
        original = "ward-a8-extended-2048.rows.gz"
        increment = "extended-2048-2304.delta.gz"
        seeds = {810002 + 4 * shard + rank for shard in range(6) for rank in range(2)}
        first, last = 2048, 2304
        expected = "3c96160b7491b3779540935f5ae59a5c9588e61b91e5c63ffd43189457a57251"

    records = {}
    for name, steps in ((original, range(0, first + 1, 32)),
                        (increment, range(first + 32, last + 1, 32))):
        with gzip.open(directory / name, "rb") as stream:
            for line in stream:
                raw, crc = line.rsplit(b" ", 1)
                if zlib.crc32(raw) != int(crc):
                    raise ValueError("Worker checksum mismatch")
                row = json.loads(raw)
                key = row["seed"], row["step"]
                if key in records or key[0] not in seeds or key[1] not in steps:
                    raise ValueError(f"Duplicate or unexpected record {key}")
                records[key] = line
    data = b"".join(records[seed, step] for seed in sorted(seeds) for step in range(0, last + 1, 32))
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError("Restored checkpoint hash mismatch")
    if destination.exists():
        if gzip.decompress(destination.read_bytes()) != data:
            raise FileExistsError(destination)
    else:
        with destination.open("xb") as stream:
            stream.write(gzip.compress(data, mtime=0))
    print(expected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("label", choices=("primary", "extended"))
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    restore(args.label, args.destination)
