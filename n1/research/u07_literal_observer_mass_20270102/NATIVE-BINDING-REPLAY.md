# Strict independent replay: the literal U01 finite path/slot source

NativeBinding.lean identifies the earlier exact path laws and
real-color transport statements directly with the native U01
physical lattice definitions, not a separately chosen coordinate
carrier. The exact native Site/coord tuple, centered child
equivalence, literal finite one-step weights, ordered color basis
adjoint action, and physical spinSeam are those of the previously
published four-file donor closure in
n1/research/u04_original_full_incident_native432_20261230/XuGap.
The native actual forward and backward edge matrix entries are
the actual shift and its adjoint entries. The path product stays
in the original positive-link/orientation order. This is a strict
finite source binding, not the all-history producer or the
complete analytic marked tilted-moment theorem. No score claim.

## Replay receipt

- Compiler: Lean 4.32.0, commit
  8c9756b28d64dab099da31a4c09229a9e6a2ef35, Linux x86_64 Release.
- Compiler executable SHA256:
  e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550.
- Mathlib exact revision: 81a5d257c8e410db227a6665ed08f64fea08e997.
- Mathlib project dependency manifest SHA256:
  357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826.
- Exact copied native donor blobs (unchanged source bodies):
  ActualSU2HaarU01 7f48375d8e14cfa82d8d0c33c8e61921c2bee424;
  ActualFiniteSU2OverlapU01 387f776c46101b6a23d1dc074ed084261e0468b5;
  ActualU1GaugeAdmissionU01 3eea8d4dbb57fa6a272ff28db5cc3b3fb1d9407d;
  ActualU1AdjointAlgebraU01 635d7ac8545257e6d8222d139484ca7f0ad06028.
- All four donor modules compiled sequentially in an isolated
  module root with -j1 --trust=0 -DwarningAsError=true, exit 0.
  Their 52 explicit reports had only standard axioms (propext,
  Classical.choice, Quot.sound or a subset).
  Source/object hashes and exact log hashes:
  NATIVE-DONOR-OBJECTS.sha256 and NATIVE-DONOR-LOGS.sha256;
  complete concatenated logs: CHECK-NATIVE-DONORS.log.
- Local PathMass, ChargedPair, NativeTransport dependencies
  were strictly compiled at these same toolchain pins; their
  object SHA256 in the final isolated module root were,
  respectively, 35131bacd636184a498485c8b721e31258ec69db7e57d551f9288e6c4f22e9cf,
  ec69598032140a24d66152c662afb57cb3e7d768556de70005cf054aab76b3b7,
  4f4b6cc6d10653df5ed02ac1df109698d00602e5de90e898cafcb7992e3bfc4d.
- NativeBinding.lean strict compilation with the same flags,
  exit 0; fourteen explicit reports, all only the three
  standard axioms. Exact source SHA256
  9dc2c4d095b74904254f124fa3238df9748bd7abd2623d5f2962340a510f2d6e,
  Git blob 473bd7c2a7a8415b1bad7a37bce5b887fd55b9e7.
  Object SHA256 0dfab67e8aa8f65f247544eb13f905fc6cc1588bc4599762f57ba37b5d220314.
  CHECK-NATIVE-BINDING.log SHA256
  3eaac068612b4ef684a3fe35f483bba21b09887090d0f6c876703efab74df51e.

The fourteen explicit new native reports cover the literal
row/column mass, child coordinate formula, native realColor
left/right orthogonality, signed local pair, realSeam square
and value as native spinSeam, actual forward/backward entry
and unitary transport, and whole path product unitary.
No object binaries are included; the recorded object hashes
are historical receipts, not assumptions of the statements.

## Source-only replay

Use a locally installed Lean executable and a fully built
pinned Mathlib project containing its cached dependency
packages. From repository root, run

    LEAN_BIN=/path/to/lean MATHLIB_PROJECT=/path/to/pinned/project \
      bash n1/research/u07_literal_observer_mass_20270102/replay_native_binding.sh

The script constructs a new temporary module root, copying only
the immutable donor sources plus the four local source modules.
It checks the exact pinned compiler and Mathlib dependencies and
source hashes; then compiles all eight modules in topological
order with strict flags and checks the new axiom reports.
It does not download external sources, mutate the upstream
Mathlib project, or use historical compiled result bytes.
The output directory can be specified by REPLAY_ROOT.
The entire replay script is supplied for reproducibility; the
individual module compilations above are the actual executed
strict receipt.
