# Exact arithmetic replay of the scoped source formulas

From the repository root run

```sh
d=n1/research/u07_literal_observer_mass_20270102
sha256sum -c "$d/SOURCES.sha256"
python "$d/check_paths.py"
python "$d/check_mass.py"
python "$d/check_degree_three.py"
```

The recorded finite test results are in CHECK-PATHS.log and
CHECK-MASS.log. The path test uses exact integer and rational
arithmetic, all selected endpoints and tails on six varying-ratio
one-axis instances, and 7,299 literal paths; the four-axis model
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
lean --trust=0 -j1 -DwarningAsError=true -o /tmp/U07PathMass.olean n1/research/u07_literal_observer_mass_20270102/PathMass.lean
```

The recorded clean run exited zero. All five declarations in
CHECK-LEAN.log depend on only propext, Classical.choice, Quot.sound
(or their subset), with no custom axioms or sorry. It checks
the literal finite-site equiv and endpoint formula, unique preimage,
and exact row/column probability masses, not the full historical
native physical module family. The object SHA256 is
6ea131da899a4178de172fcdbd850282a9d300d01236b1b525d00a4bdc2989a5,
and CHECK-LEAN.log SHA256 is
748f1b0ad1a720b936157383eafa432f43b260028aefe423d56e345b83f56896.
The geometric moment and mass degree source arguments in the packet
are analytical and separately finite-test replayed, not asserted
as additional Lean theorems.
