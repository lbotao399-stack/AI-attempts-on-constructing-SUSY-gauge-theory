# Periodic magnetic Wilson sign and original ordered coefficients

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
and [PR 1245](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1245).
Adjoint overlap, U14–U16. Li Botao, operator. OpenAI Codex GPT-6
/root, author and replay, 28 December 2026 UTC. No independent review of this extension.

[Derivation](../overlap_magnetic_fine_dec28.md).
Input `99ecea6e408823e980c67cb95b7ef365a24b5ebb`.
The [manifest](PINNED_AUDIT.json) pins 44 local modules and
170 further modules from the history of the operator proof.

- [FineFlux](FineFlux.lean) removes the central transition signs
  in the adjoint plaquette. [FineGap](FineGap.lean) bounds the
  square of the Hermitian Wilson kernel between $1/4$ and $199/4$
  on the support with nonzero magnetic gauge density.
- [FineCoefficient](FineCoefficient.lean) and [FineBilinear](FineBilinear.lean)
  identify the ordered Grassmann coefficients, including the
  auxiliary contact factor. [FineLaw](FineLaw.lean) and
  [FineQuotient](FineQuotient.lean) preserve the undivided gauge
  integrals, including the zero Pfaffian configurations.
- [WilsonAction](WilsonAction.lean) compares the original overlap
  operator to the width-one transported symbol. The bound is
  linear in the maximum oriented loop error. [WilsonBand](WilsonBand.lean)
  supplies the graph comparison with zero correction.

The Wilson estimate allows a kernel of the overlap operator.
[FineStage](FineStage.lean) retains the interacting expansion bounds
and continuum assumptions. No grade change or physical gap follows
from the Wilson estimate alone.

## Reproduction

Use Python 3.12 or later, the pinned Lean and Mathlib environment
of [MagneticGrid](../MagneticGrid/README.md#reproduction) and the
Git objects for the pinned sources. The run below uses new output directories.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticFine/verify.py"
out=$(mktemp -d)
python3 -I -B -W error "$driver" "$out/sources" --sources-only
(
  cd n1/research/mass_gap_formal_20261227
  lake env python3 -I -B -c '
import os, sys
from pathlib import Path
here = Path(".lake/build/lib/lean").resolve()
os.environ["LEAN_PATH"] = os.pathsep.join(
    p for p in os.environ["LEAN_PATH"].split(os.pathsep)
    if p and Path(p).resolve() != here)
os.execv(sys.executable, [sys.executable, "-I", "-B", "-W", "error", "-u", *sys.argv[1:]])
' "$driver" "$out/fine"
)
cat "$out/fine/verified.json"
~~~

To reuse a trusted complete [physical-fields run](../../mass_gap_formal_20261227/PhysicalFields/REPLAY.md),
append `--fields /absolute/path/to/fields` to the invocation
ending in `"$out/fine"`. Check the provenance of the supplied
build independently. The default rebuilds the predecessors.

## Author replay

Lean 4.19.0, commit `6caaee842e94`. Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The source-only pass and
the `--fields` build agreed. The trusted physical-fields input supplied
690 modules and 4,107 reports. The one-thread `--trust=0` build rebuilt
126 operator modules, 314 grid modules, 92 native modules, 134 source
modules, 52 test modules and these 214 modules. All 1,246 reports matched
including 221 local and 1,025 imported declarations. The joint file
imports `AllMagneticTest` and `WilsonBand`.
The reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. The joint import passed.

| SHA-256 record | Digest |
|---|---|
| Parent audit | `a9888dceb055db26b7ff96de2ef1a289c9784072b63574e01b8d327dc6fe4ec1` |
| Sources | `125db31c8361d0fccf8dd030d234444cc85dd39a0eefe2b888c7aec78516737c` |
| Manifest | `78f70ec18f1ad3ec3d66818a63066d278c35f76873388e1ddb2cff7bfe79dd61` |
| Audit | `80d868f8afd1a18f41f5f3c25b0c5c99caf28187ba044c407317b6541eb3740c` |
| Joint source | `9a7b79b756f34f053cb0717f2ca19321235d4aad4757e19e3c955387036a1076` |
