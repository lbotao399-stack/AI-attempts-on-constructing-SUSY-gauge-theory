set -e
cd "$(dirname "$0")"
python3 - <<'DECODE'
from pathlib import Path
from hashlib import sha256
import base64,gzip
b=gzip.decompress(base64.b64decode(Path('hypergraph.gz.b64.txt').read_bytes()))
assert sha256(b).hexdigest()=='4b28c81ba5a29fa4000586616e5dd3e6323c62e27bf4d6fa856016739e4c2488'
Path('native48_orbit_shell_hypergraph.json').write_bytes(b)
DECODE
for f in *.csv.txt *.lean.txt; do cp "$f" "${f%.txt}"; done
python3 make_interface82.py
clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_near_interface82.cpp -framework Accelerate -o ./native_if82
for m in 0 1 3; do VECLIB_MAXIMUM_THREADS=1 ./native_if82 native48_orbit_shell_sixth_4ax_input_125.txt 10 "$m" > "if82-$m-125.csv"; done
for m in 1 3; do VECLIB_MAXIMUM_THREADS=1 ./native_if82 native48_orbit_shell_sixth_4ax_input_131.txt 11 "$m" > "if82-$m-131.csv"; done
python3 native48_orbit_shell_sixth_interface82_exact.py 1
python3 native48_orbit_shell_sixth_interface82_exact.py 3
shasum -a 256 if82-joined-1.json if82-joined-3.json
