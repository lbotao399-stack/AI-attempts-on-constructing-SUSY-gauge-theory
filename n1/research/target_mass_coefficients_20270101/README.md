# A positive-mass bound for the ordered centered pair

Fix a fermion lattice of period $N$, a gauge lattice of period $2N$, a real bare coupling $\beta$ and a cutoff $c$ satisfying `Paper.IsCutoff`. Take the opposite seam and the original massless Wilson–Majorana denominator $Z_0$. Let $P(z)$ be the integrated partition function with $D$ replaced by $D+z(1-D)$, divided by $Z_0$. Set $Q=[z^2]P$. All readings below use these same data.

## What is proved

1. [Coefficient signs](TargetMassCoefficients/Density.lean) hold before gauge integration, even with no index guard. At every $t>0$, the [absolute coefficient sum](TargetMassCoefficients/Partition.lean) is exactly $P(t)$ and the [susceptibility](TargetMassCoefficients/Susceptibility.lean) satisfies
   $$0\le Q\le (P(t)-1)/t^2.$$
2. Let $p_j(U)$ be the corresponding coefficient densities, including the Wilson weight and division by $Z_0$. Let $X(U)$ be the ordered two-generator density with the same normalization and let $C$ be charge conjugation lifted to the lattice. The [centered identity](TargetMassCoefficients/CenterSquare.lean) is
   $$\|X-Cp_0\|_F^2=2p_1^2+4p_0p_2.$$
   The raw square has the additional term $12N^4p_0^2$. Both equalities include configurations with a singular massless matrix.
3. Add [the index guard](../target_centered_susceptibility_20270101/TargetCenteredSusceptibility/Guard.lean) `OnSupport N c`. Then $p_1=0$. For any measurable coefficient matrix $L(U)$ with finite vacuum second moment, [`insertion`](TargetMassCoefficients/Insertion.lean) gives
   $$\int\left|\sum_{i,k} L_{ik}(X_{ik}-C_{ik}p_0)\right|dU
       \le 2\sqrt{Q\int\|L\|_F^2p_0\,dU}.$$
   The sum is bilinear. The coefficients may depend on all gauge links. No factorization of the two readings is used.
4. Fix one stored link, generator and first slot. Contract the second slot against a row $b(U)D'(U)$, where $D'$ is the actual derivative `Paper.overlapSlope`. [`deletion`](TargetMassCoefficients/Deletion.lean) bounds both the integrated absolute reading and the modulus of the original expectation by $2B\sqrt Q$ when the row has Euclidean norm at most $B$ on the Wilson support and $b$ is continuous on regular fields. [`finite_deletion`](TargetMassCoefficients/Finite.lean) supplies a finite row bound at fixed geometry.

## Two ways to use the result

[Array.lean](TargetMassCoefficients/Array.lean) provides two entry points. `from_one_mass` gives $2B\sqrt{P(t)-1}/t$ from a single positive-mass reading. `on_array` uses the four full ordered bilinear readings of a [`OneArray`](../target_reconstruction_20261230), with the original spacing and the actual field matrix. It needs one row recovering the sum of the two bilinears. The readings include coincident pairs.

This addresses one part of the [ordered deletion calculation](../native_referee_source_packet111_20261230/PR1639-Step25-actual-raw-exact-separated-variation-to-centered-Wick-equation-deletions-dec30.md) and the [two-slot source estimate](../native_referee_source_packet140_20261230/PR1639-target-hard-two-literal-massless-fixed-local-additive-Pf-source-receiver-dec30.md). It gives no cutoff-uniform estimate of the mass response, no identification of a refitted positive-mass trajectory with $P(t)$ and no bound for an arbitrary spectator word. Applying the result to a selected sequence requires the guard on that same sequence. No premise of `Paper.SuperYangMills` is taken as input.

[Proof and normalization](PROOF.md) · [Build and kernel replay](RECEIPT.md) · [Joint Lean entry](CheckMassCoefficients.lean) · [Declaration list](declarations.tsv)
