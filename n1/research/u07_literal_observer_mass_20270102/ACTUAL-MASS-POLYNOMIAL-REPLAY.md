# Strict replay of the literal actual finite physical mass polynomial

ActualMassPolynomial.lean constructs the exact affine polynomial of
the original actual U01 ordered Majorana matrix, and its full ordered
Berezin coefficient (same physical slotOrder, permutation signs,
pair factors and constant factorial/power divisors). Evaluation
recovers the literal original fieldWord/vacuum/leftSourceCoefficient
for every real mass including zero and singular gauge configurations.
The polynomial degree is bounded by half the number of unused slots.
Given coefficient integrability on the actual original Haar space,
the actual integrated numerator is a finite sum of physical coefficient
integrals times powers of the same scalar mass. Nothing is divided
by a configuration-dependent Pfaffian. The integrability premise
is explicit; the proof is not the native all-depth generated history,
the marked integrated RG norm, or a physical mass gap.

* Lean 4.32.0 Linux x86_64 Release, compiler commit
  8c9756b28d64dab099da31a4c09229a9e6a2ef35, executable SHA256
  e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550.
* Mathlib commit 81a5d257c8e410db227a6665ed08f64fea08e997,
  project manifest SHA256
  357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826.
* Source ActualMassPolynomial.lean Git blob
  8c23a93ffa4d887eb5367d6b8db455bbbccebd04, SHA256
  5d4ce8ab7690c9ae7c56a1462c92916847f36ae3ebd8f77f62fd455167db6c16.
* Dependency exact ActualMassRow at its strict replay source
  ce317d67a90c9b0f25e792d49722b2cbe338ee88, object SHA256
  3d6e01efe9050518c7286d5a3868f75739f010b8fd13d24ad56ccd3f92c520ad.
* Strict replay --trust=0 -j1 -DwarningAsError=true exit0; no
  warnings or errors. Object SHA256
  727cd8d32f4be10ad81593e6fa1e3cdb83abac51f8804ff74100b8745cad3bd7.
  CHECK-ACTUAL-MASS-POLYNOMIAL-LEAN.log SHA256
  a13e58b40abfb77475c7c9491b56032191dcdc1970134d6621a04c55881b3b33.
  Six explicit named theorem reports (integrated numerator, affine
  coefficient, ordered-word evaluation, original fieldWord, vacuum,
  left-source evaluation), all propext, Classical.choice, Quot.sound
  only; no sorryAx or extra axiom.

With the pinned Mathlib and strict prior ActualMassRow and NativeBinding
objects on the Lean path, from repository root:

    lean --root=. --trust=0 -j1 -DwarningAsError=true \
      n1/research/u07_literal_observer_mass_20270102/ActualMassPolynomial.lean

This is a finite actual raw-source theorem. No U1 grade transition.
