"""Use the pinned local checkout in memory. Do not distribute the generated input."""
from hashlib import sha256
from pathlib import Path

SELECTION = {
    "Cliff": ("Lattice/Cliff", "ad109e1a00a03e7b0a600bb9caa7661e9a07092d114c2c17b8cf7eb7f6edc46e", [10,32,34]),
    "Sheet": ("Matter/Rep", "4433138827fe428d13425c301da2ff00a125324fe80f96a44be34db337882cab", [29]),
    "PairMetric": ("Matter/Pair", "5cf24fe1b61480d602ee633ae06fb8367e551d63a6adf55b28552f1c6e7b0ea3", [23]),
    "Op": ("Operator/Basic", "b4a0c9a3c4b5069cf17d16368846dbb24b852db23273ff8a32a74b44fb4d4c0e", [19]),
    "Coord": ("Fock/Coord", "bae8a109e7f438e0de325dc8224223429c1f61de9323598f36a8cc21d531bff4", [12,15,25,26]),
    "Pairs": ("Fock/Pairs", "71bd4cf8df418f83f5362f0bba4e255ddfd4f7a6b93fd89d5e11d036b5b3321b", [13,14]),
}

def source(root):
    template = Path(__file__).with_name("Pinned.lean.in").read_text()
    for tag, (name, digest, lines) in SELECTION.items():
        f = Path(root) / "YM/CF" / (name + ".lean")
        body = f.read_bytes()
        if sha256(body).hexdigest() != digest:
            raise ValueError("Unexpected source bytes in " + str(f))
        src = body.decode().splitlines()
        marker = "-- @" + tag
        if template.count(marker) != 1:
            raise ValueError(marker)
        template = template.replace(marker, "\n".join(src[n-1] for n in lines))
    return template

if __name__ == "__main__":
    import subprocess, sys
    sys.exit(subprocess.run(["lean", "-j1", "-DwarningAsError=true", "--stdin"],
                            text=True, input=source(sys.argv[1])).returncode)
