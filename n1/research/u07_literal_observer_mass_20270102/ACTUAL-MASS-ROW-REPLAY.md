# Strict actual finite signed mass row and all-AP phase replay

ActualMassRow.lean proves the exact signed Weyl pair from the actual
U01 chargeSpin entries, then its full site/color sum in the original
Slot carrier. It proves the affine physical majorana and equation
row increments from the original massive/overlap definition, not a
different mass parameter. The actual sixteen smallest AP sign modes,
opposite momenta, winding, exact spin seam phase, and native flat
link shift eigenvector use the literal Site/coord/advance/shift of
the independently replayed U01 NativeBinding closure. No massless
overlap inverse, physical gap, interacting all-history mass fit or
source tilt is inferred from these finite identities.

* Lean 4.32.0 Linux x86_64 Release, compiler commit
  8c9756b28d64dab099da31a4c09229a9e6a2ef35, executable SHA256
  e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550.
* Mathlib commit 81a5d257c8e410db227a6665ed08f64fea08e997,
  project manifest SHA256
  357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826.
* Source ActualMassRow.lean exact Git blob
  ce317d67a90c9b0f25e792d49722b2cbe338ee88, SHA256
  5cb8432f8111d60351bae3080306d77d77f94e366dd60568bda2cf6e485c1844.
* Previously strict NativeBinding donor closure is recorded in
  NATIVE-BINDING-REPLAY.md (four actual donor sources, 52 reports,
  and NativeBinding 14 standard-axiom reports). Its actual object
  SHA256 is 0dfab67e8aa8f65f247544eb13f905fc6cc1588bc4599762f57ba37b5d220314.
* ActualMassRow strict replay --trust=0 -j1 -DwarningAsError=true,
  exit 0, no warnings/errors. Object SHA256
  3d6e01efe9050518c7286d5a3868f75739f010b8fd13d24ad56ccd3f92c520ad.
  CHECK-ACTUAL-MASS-ROW-LEAN.log SHA256
  02f736360122df79a834ac2d28654bcf55fa8cfeb9bedc156112977659233a5e.
  Eleven printed reports (including actual_flat_shift_mode) all
  depend only on propext, Classical.choice, Quot.sound or a subset;
  no sorryAx or extra axiom. Earlier failed drafts are not accepted.

With the pinned Mathlib and strictly compiled NativeBinding dependency
on the Lean path, run from repository root:

    lean --root=. --trust=0 -j1 -DwarningAsError=true \
      n1/research/u07_literal_observer_mass_20270102/ActualMassRow.lean

Scoped exact finite native proof only. No U1 grade transition.
