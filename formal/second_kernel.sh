#!/bin/sh
# Check the theorems named in paper/claims.json with a second, independent Lean kernel.
#   sh formal/second_kernel.sh DIRECTORY     (after formal/receipt.py DIRECTORY)
# The kernel is nanoda, written in Rust; lean4export writes the proofs in the format it reads.
# Needs cargo. Every declaration on which the theorems depend is checked from the axioms.
set -e
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$1" && pwd); k="$root/kernel"
export ELAN_HOME="$root/elan" PATH="$root/elan/bin:$PATH"
mkdir -p "$k"; cd "$k"
[ -d nanoda_lib ] || git clone -q https://github.com/ammkrn/nanoda_lib
[ -d lean4export ] || git clone -q https://github.com/leanprover/lean4export
git -C nanoda_lib -c advice.detachedHead=false checkout -q 7aa17cf
git -C lean4export -c advice.detachedHead=false checkout -q v4.32.0
(cd nanoda_lib && cargo build -q --release); (cd lean4export && lake build -q)
python3 -I - "$here/../paper/claims.json" "$k" <<'P'
import json, sys
steps = [s["lean"] for s in json.load(open(sys.argv[1]))["steps"] if s["lean"]]
names = [t for s in steps for t in s["theorems"]]
open(sys.argv[2] + "/args", "w").write(" ".join([s["module"] for s in steps] + ["--"] + names))
json.dump({"export_file_path": sys.argv[2] + "/export.ndjson", "use_stdin": False, "num_threads": 16,
           "stack_size_bytes": 1 << 30, "nat_extension": True, "string_extension": True,
           "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": True,
           "pp_declars": names, "pp_output_path": sys.argv[2] + "/statements.txt",
           "print_success_message": True}, open(sys.argv[2] + "/config.json", "w"))
P
: > statements.txt
cd "$root/project"
lake env "$k/lean4export/.lake/build/bin/lean4export" $(cat "$k/args") > "$k/export.ndjson"
"$k/nanoda_lib/target/release/nanoda_bin" "$k/config.json" | tee "$k/result.txt"
