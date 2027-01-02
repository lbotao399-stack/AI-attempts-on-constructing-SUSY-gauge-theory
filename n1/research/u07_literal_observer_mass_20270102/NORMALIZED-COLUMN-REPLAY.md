# Strict normalized-column replay (same-source exact algebra)

The source proves the ordered identity for two source columns with two-sided
reading inverses, its norm bound, and the exact backward geometric sum. It
does not furnish the physical source columns or the actual local operator
estimate; those belong to the analytic same-bank chain.

* Lean 4.32.0 Linux x86_64 Release, compiler commit
  8c9756b28d64dab099da31a4c09229a9e6a2ef35, executable SHA256
  e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550.
* Mathlib commit 81a5d257c8e410db227a6665ed08f64fea08e997,
  lake-manifest SHA256 357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826.
* Native source NormalizedColumn.lean SHA256
  d0eda547ca9d9a04d97e4341c1e8fc9504105566e9e2ddeba4c483d1454d2b65,
  Git blob 5dcd754d9280ed1c46d3787caed0a4b141b47132.
* Strict flags: --trust=0 -j1 -DwarningAsError=true, output exit 0.
  Olean SHA256 2f40e99d3277e25a1de7ef42cdf939880571ead8b39a1604afda03f06b321c38.
* Three theorem axiom audits, all and only standard
  propext, Classical.choice, Quot.sound, reproduced in
  CHECK-NORMALIZED-COLUMN.log (original unmodified output SHA256
  c28906b8df3b67dbf82787cb7b4afc9a5503bea12f8c9d37a0eed1ad41c440c0). No sorry, custom axiom, oracle or
  imported repo theorem used in this file.

With the pinned Mathlib built/cached, run from repo root using its Lean
4.32.0 environment:

    lean --root=. --trust=0 -j1 -DwarningAsError=true \
      n1/research/u07_literal_observer_mass_20270102/NormalizedColumn.lean

No score transition: the normalized-column identity is a kernel-checked
consumer algebra, and the actual upstream columns remain independent.
