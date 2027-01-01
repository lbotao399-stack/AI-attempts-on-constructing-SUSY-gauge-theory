# Moving a whole cluster by a Euclidean enclosing test

This Lean 4.32 construction packet proves the geometric estimate and conditional translation bound in [§3 (5)–(8) of the rapid Ward argument](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md). The main theorem is [`TargetEnclosingTest.all_motions`](TargetEnclosingTest/Final.lean). It uses a single split of the full set of marks and keeps the original gap on **every** sublist crossing the split. It allows two labels on one side to have identical centers.

For $n$ labels with diameter $R>0$ the proof selects an oriented coordinate axis with gap $g=R/(2(n-1))$. At distance $s\ge0$ the gap is at least $g+s$. For a crossing sublist let $F(s)$ denote the reading at that translation. Assume the local laws below with isolated reading bound $L/(g+s)^{5+M}$ for an integer $M>0$. If $F(s)\to y$ then
$$
                 |F(0)-y|\le \frac{B L}{M g^M}.
$$
The positive margin fraction $c\le1/16$ and the nonnegative constant $B$ are chosen before the centers, split, sublist, $M$, $L$ and readings. They may depend on the finite label type. This order allows one common set of constants at fixed word length.

## What the application supplies

[The predicate `Laws`](TargetEnclosingTest/Motion.lean) at each $s$ requires a symmetric stress reading, conservation away from the spectator balls, the translation Ward identity on compact separating plateaus, and local bounds for the projected entries on isolated patches in the indicated frames. [`reduce`](TargetEnclosingTest/Kernel.lean) admits a point kernel on each such patch. These bounds must apply to the completed spectator product including all its internal coincidences. The theorem accepts any limiting value $y$. For (8) one must supply convergence to the factored sector reading, with its correct label order.

The packet constructs the tests, their jets, the frames, the partition, the common constants and the integration estimate. It supplies no microscopic Ward identity, bound on a sharp-time insertion between heat factors, rotation law of the completed product, or identification of a sector limit. No spectral threshold is used. In particular it does not construct `OneInputs` or assert `Paper.SuperYangMills`.

* [Proof, source conventions and interfaces](PROOF.md)
* [Joint import and axiom queries](CheckEnclosingTest.lean)
* [Verification and reproduction](RECEIPT.md)

Research for #1639 and #305 by Guo Shaoyang (@guoshaoyang-pku), with OpenAI GPT-6.3 Astra. No score or target change.
