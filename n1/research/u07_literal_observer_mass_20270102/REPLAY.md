# Exact arithmetic replay of the scoped source formulas

From the repository root run

```sh
d=n1/research/u07_literal_observer_mass_20270102
sha256sum -c "$d/SOURCES.sha256"
python "$d/check_paths.py"
python "$d/check_mass.py"
python "$d/check_degree_three.py"
python "$d/check_first_charged.py"
```

The recorded finite test results are in CHECK-PATHS.log and
CHECK-MASS.log. The path test uses exact integer and rational
arithmetic, all selected endpoints and tails on nine varying-ratio
one-axis instances (including the original m≥5 smoothing regime), and 243,981 literal paths; the four-axis model
is the Cartesian product. The mass test uses exact rational
polynomial arithmetic for 360 positive-mass evaluations across
nullity 0,4,8,12, distinct positive heights and multiple
multiplicities. It also checks 90 exact third charged and second vacuum
coefficients including all listed nullity strata. The degree-three recurrence test uses 114 exact stages of an example
triangular upper recurrence with three genuine lower mass degrees.
It is an arithmetic test only, not an actual physical hit estimate.
These checks are not a replacement for the
analytic all-n, all-ratios and all-height proofs in README.md.
No full native Lean replay or actual all-depth source estimate
is claimed. The literal first-box equivalence and exact one-step row and
column masses are now independently checked in Lean 4.32.0,
commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, Mathlib revision
81a5d257c8e410db227a6665ed08f64fea08e997, using the exact dependency
lock in [the U11 packet](../u1_same_raw_word_graph_20270102/lake-manifest.json).
Existing assessments/index are unchanged.

From the repository root, with LEAN_PATH set to the dependency lock's
built library roots:

```sh
lean --trust=0 -j1 -DwarningAsError=true -o /tmp/U07NativePathMass.olean n1/research/u07_literal_observer_mass_20270102/PathMass.lean
```

The recorded clean run exited zero. All six declarations in
CHECK-LEAN.log depend on only propext, Classical.choice, Quot.sound
(or their subset), with no custom axioms or sorry. It checks
the literal finite-site equiv and endpoint formula (including the
actual nested tuple Site shape), unique preimage,
and exact row/column probability masses, not the full historical
native physical module family. The object SHA256 is
35131bacd636184a498485c8b721e31258ec69db7e57d551f9288e6c4f22e9cf,
and CHECK-LEAN.log SHA256 is
c6a7f14370ac42ec117f216b01a8da260cdf9b6f6272298de7ce0ac59b13d52b.
The geometric moment and mass degree source arguments in the packet
are analytical and separately finite-test replayed, not asserted
as additional Lean theorems.

The literal local charge-two singlet rotation proof is separately
checked on the same Lean 4.32 environment:

```sh
lean --trust=0 -j1 -DwarningAsError=true -o /tmp/U07ChargedPair.olean n1/research/u07_literal_observer_mass_20270102/ChargedPair.lean
```

Both declarations in CHECK-CHARGED-PAIR.log depend on only the three
standard axioms. The actual object SHA256 is
ec69598032140a24d66152c662afb57cb3e7d768556de70005cf054aab76b3b7;
the log SHA256 is
b1c8c2053e9a75703d91903a60cda5478070e58e4eb8073f5e3b3809ef1ae3cc.
This proves the exact color-singlet rotation without changing
the original two-spin-slot ordering in a noncommutative coefficient
algebra. The historical native generator and relative-frame
identifications are source-pinned in CHARGED-RUNNING-CROSSWALK.md;
a new native physical selected hit proof is not claimed.

The signed real adjoint color × spin transport and any ordered
product are also separately checked:

```sh
lean --trust=0 -j1 -DwarningAsError=true -o /tmp/U07NativeTransport.olean n1/research/u07_literal_observer_mass_20270102/NativeTransport.lean
```

The clean run exited zero with four declarations in
CHECK-TRANSPORT.log, standard axioms only. Object SHA256
4f4b6cc6d10653df5ed02ac1df109698d00602e5de90e898cafcb7992e3bfc4d;
log SHA256
19aa0b4eb37436fcd8e52c23ddf4560167cac38010f94419fef78c633ccc2e03.
This checks the complexification of real orthogonal color,
the AP seam scalar of square one, trivial four-dimensional
spin lift and ordered list product; no probability
or gauge-independent chosen transport is assumed by this
algebra. The additional direct binding to the historical
actual U01 definitions is being built and is not included
in this receipt.

The first charged Gaussian exterior algebra test in CHECK-FIRST-CHARGED.log
uses 27 exact rational positive covariance examples, checks the full
disconnected normalization and the retained four-slot term. It is
not a calculation of a physical lattice coupling, alpha or source cap.

## Literal native source binding (strict current receipt)

See NATIVE-BINDING-REPLAY.md and replay_native_binding.sh
for the independently replayed four-file original native U01
closure and the new direct finite NativeBinding.lean proof.
All 52 donor and 14 binding explicit axiom reports are standard
only, strict exit 0 at the exact original 4.32 toolchain. This
finite source binding does not constitute a full native selected
history or the analytic local/tilted moment source replay.

Additional exact finite diagnostics can be rerun with
python "$d/check_direct_geometry.py",
python "$d/check_native_local_kinetic.py",
python "$d/check_rough_faces.py", and
python "$d/check_spin_pair_reality.py".
Their recorded original logs are CHECK-DIRECT-GEOMETRY.log,
CHECK-NATIVE-LOCAL-KINETIC.log, CHECK-ROUGH-FACES.log and
CHECK-SPIN-PAIR-REALITY.log. The checks are independent finite
arithmetic diagnostics, not a proof of the general conditional
analytic donor assumptions.
