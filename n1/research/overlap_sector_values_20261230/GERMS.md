# From local analytic Euclidean words to invariant vectors

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap, D12. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proof and CPU checks. The source input was `8f2da8a87e6e7abdb20ae21726e281299b7b9b3a` with the invariant lift and Lorentz corner packets.

This second proof of the Lorentz part of [Sectors, Theorem 1](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L160-L205) starts before the projection onto translation-invariant vectors. It requires no measure for the boost generator and no prior continuity of the projected words.

## The Euclidean input

In [LoGermClaim](LoGermClaim.lean), a total family of Hilbert vectors is related to words $F_i(0)$ by changing the center. Here *total* refers to the complex span of the original family before any centering or projection. A change of center allows a real translation and forward Euclidean time translations on the two sides. Thus a word may first be moved up in Euclidean time so that it can be turned through a full period inside the positive half-space.

Each $F_i(a)$ returns up to sign when $a$ increases by $2\pi$. At each angle $a$ there is a holomorphic Hilbert vector $W$ in a disc about zero, possibly depending on $i,a$. On its real diameter $W(t)$ is related to $F_i(a+t)$ by a change of center. On its imaginary diameter $W(-it)=U(D(t))F_i(a)$ with
$D(t)=\mathrm{diag}(e^{t/2},e^{-t/2})$.
This is the local analytic-vector input corresponding to [Symmetry, Theorem 4(b)](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md#L159-L167) and [Rotations, §6](../overlap_adjoint_20261205/overlap_rotations_dec26.md#L485-L533). Existence of these local words and rotation germs for the physical hierarchy remains an input.

## Proof

* [Existence and uniqueness](LoHeat.lean) of the positive-time operators follow from the forward spectrum alone. The same diagonal measures determine all real translations and the multipliers $e^{-t p_0}$ for $t\geq 0$. [Polarization and Fourier uniqueness](LoShift.lean) make every change of center invisible after projection. This part uses the joint calculus of real translations already in GoT.
* [Projecting the disc](LoPatch.lean) leaves an exact real restriction. This also proves [continuity](LoContinuity.lean) on the real line. For small $t$, [holomorphic uniqueness](LoImaginary.lean) and the real boost group law give $W(z-it)=U(D(t))W(z)$ on a smaller disc for the projected germ. So its [norm](LoVertical.lean) only depends on the real part.
* At a maximum of the periodic real norm, the [maximum modulus principle](LoPeak.lean) for Hilbert-valued functions makes the germ constant. The [open and closed level](LoFlat.lean) argument propagates constancy to all angles. Odd full turns therefore project to zero. Local invariance under the boost gives invariance under every rapidity by finite subdivision. The single-boost result for the spin cover and [totality](LoGEnd.lean) give invariance of all translation-invariant vectors.
* With Seed and the original field covariance, the previous polynomial-orbit proof gives the full Poincaré commutation law. Graded locality, uniqueness of the vacuum, charge assumptions and a mass gap are absent from this implication.

The standalone statement is `LoGermClaim` and the entry is `LoGEnd`. The 11 Lean modules contain 21 theorems and 13 definitions. The module checks use Lean 4.19.0, `-j1 --trust=0`, and the same Mathlib and project objects as the Lorentz corner packet.
