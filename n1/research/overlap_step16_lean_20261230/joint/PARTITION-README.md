# Explicit smooth joint integer-translate partition and compact-limit extender

Local Step16 supplement to LatticeWeight.lean, no GitHub claim/edit, no
Codex process. Human operator Renko6626; OpenAI native inherited-model
subagent. The independent review lane may inspect the locked source.

## Mathematical construction

Let H=Real.smoothTransition in Mathlib, smooth and equal to 0 on
(-∞,0] and 1 on [1,∞). Define h(t)=H(t+1)-H(t) (as a complex number).
Then h vanishes outside (-1,1). For x in ℝ, exactly the possibly
nonzero shifts j=floor(x),floor(x)+1 suffice; their sum is 1 by
telescoping. This avoids dividing by an infinite normalizer.

On actual JointSpace k = Fin k → EuclideanSpace ℝ (Fin 4), flatten
coordinates by the same finProdFinEquiv : Fin 4 × Fin k ≃ Fin (4*k)
used by LatticeWeight.lean. For n in Fin (4*k) → ℤ define

  χ_n(x)= ∏ q, h(jointCoord(q,x)-n(q)).

The pointwise sum over n is 1 via finite Cartesian product of the
two possible active shifts for each coordinate. This includes the
zero-list case (empty product, single n). Each χ_n is literally the
translate of one compact jointBump by translationCenter(k,n).
For nonzero χ_n, each coordinate difference has magnitude <1, hence
each 4-vector has Euclidean norm ≤2, and the sup norm on JointSpace
is ≤2. Thus its topological support is compact and contained in the
closed radius-two ball about the center. The support of every derivative
is contained in the same ball. For each fixed order i, the derivative
of the underlying jointBump is continuous and compactly supported,
hence bounded; translation preserves the derivative norm. A finite
sum of the individual bounds controls all i≤r uniformly over n and x.
The constant need not be uniform in k or r.

The exact compact-test submodule compactTests(k) consists of the
actual joint Schwartz tests with HasCompactSupport. Multiplication
by χ_n is bundled as localize(k,n) : Schwartz →ₗ compactTests, with
proved pointwise formula. A compact test meets only finitely many
partition cells: its norm is bounded on its compact support; nonzero
χ_n f forces the center radius ≤ that bound+2; hence all active n
belong to a single finite integer box. Therefore the finite sum of
the localized tests equals the original compact test as an element
of that submodule. The theorem localize_limit_reconstruct establishes
the corresponding countable-sum identity for an arbitrary single
compact-limit linear functional L.

The final extendCompactLimit constructs a continuous complex-linear
functional on all Schwartz tests from L under only the named uniform
local jet inequality on its localized tests. It discharges the smooth
partition inputs of the prior LatticeWeight post-limit extender
using the explicit construction, derivative bound, and radius
geometry. extendCompactLimit_apply gives the absolutely convergent
sum formula; extendCompactLimit_agrees proves exact equality with L
on the entire compact-test submodule. This preserves any contact
prescription encoded in L and does not replace it with an extension
chosen by a separate law. It applies only once L and its *uniform*
local jet estimate have been obtained from the written physical
cutoff-then-volume argument. It does not infer uniform tails of the
original finite-volume family from post-limit bounds.

## Source pins and scope

See joint/README.md for the exact source inputs: main 55e2bc6661418f7c8ba06e46b59394c7bd7e5a5d, owner #1639 bf41dc2f4a6efb05ba9ac3c24fa6839f381c732c,
Limits blob 6cb1cb6755310124994ad9b99596bf95b2c66336 §§4–5,
Products blob 6e9b4c707fe61b3e652d119cd70eb058fc749b41,
Paper.Target blob 3eae9ed00cd7d846fecfd394bc818743f6308a6a.
LatticeWeight.lean unchanged exact SHA256
2a5bb93c975df86bdb5116d9e8a12bca7e1d258ea87f6ab9e355c0beab43d4e4.

Remaining for full Step16: identify L on this very compact-test
space with the selected contact-completed physical limit of Products,
not by extending only separated tests; prove the physical uniform
joint compact jet bound (Limits §§4–5 product-to-joint Fourier
calculation still needs coefficient integration by parts and
convergent product Fourier expansions, plus actual preceding physical
estimate and fixed-regulator source matching). The smooth partition
construction and compact recombination are no longer open assumptions.
No uniqueness of full measure or whole physical theorem is claimed.

## Replay

Lean 4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
Commands from issue1655-review/flat-assembled:
  export PATH=$LEAN_432_BIN:$PATH
  set -o pipefail
  lake env bash -c 'cd ../step16-prep/joint; lean -o LatticeWeight.olean LatticeWeight.lean' >../step16-prep/joint/partition_dependency.log 2>&1
  lake env bash -c 'cd ../step16-prep/joint; export LEAN_PATH="$PWD:$LEAN_PATH"; lean Partition.lean' | tee ../step16-prep/joint/partition.log

Observed compiler exit 0 for both commands. Partition.lean has 436 lines,
28 printed axiom audits, each exactly propext, Classical.choice, Quot.sound,
no forbidden proof tokens or compiler warnings. The dependency .olean is
a local generated artifact, not a source deliverable.
Locked Partition.lean SHA256:
8cbf1c4ffbd81b39b6f00b0b2d8790afe01639afe452b65beca1f6aa6423c0c0
partition.log SHA256:
7d72dc50de8a250f1745baae77e9542f2a72ac58e655d24daab7fb79b34c4b0d
