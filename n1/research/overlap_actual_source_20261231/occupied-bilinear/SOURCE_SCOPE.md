# Source-first scope of owner auxiliary fiber and occupied pairing

Input main `79291abedfb9487f0611b92140a3ba7b2ec7365b`, owner PR #1639 `6bd1efd2caecae8fc69281ea92b8634e07bde2ed`, review PR #2018 `bc16f7abbce8c20756d587156405f5a2a6a8928b`. Owner `Paper.Bilinear` blob `63687cbe831fb61da2777548ff6a8f736badf4bf`, `Paper.Step11` blob `eb9be56f62a357ac1b56c3e5abb8146bdf3635ff`, `Paper.Target` blob `967fa99dc901bf0d66349b641fde1156cf62364c`. `Paper.Bilinear.fiber_bilinear` lines 79--120, specifically the internal pair lemma `t` lines 89--101, and `Paper.Average.rawAverage/raw_one/fiber_raw/fiber_average` lines 302--326. `Paper.Partition.partition_function` lines 26--41, `Paper.Functional.finite_functional` lines 106 ff. `Paper.Bilinear.quarter_bilinear` and `bilinear_vanishes` lines 123 ff., Step11 last target-integral clause.

#2018 `actual-centered-target-fixed-period-all-order-cutoff-limit.md` blob `707829ca9354f462e1a03b47049e672b8c43136a`, §§1--2. `actual-centered-bilinear-two-chiral-birth-joint26.md` blob `e01fad20d2b797383402a3ba429a084bc5d123b8`, and `actual-corrected-physical-source-integrated-finite-fixed-period.md` blob `a4009e970ece3eb6e07a4728d4af67671ef71de2`. Original `overlap_occupied_words_dec24.md` blob `72170af7001bbbb355ebe1409d7f09eb4df5b1f1`, §1, (1)--(3), proof §2. Original `measure_and_chiral.md` blob `1fd51842e3580d4434ec28a75565c891257b1d13` §1. The existing donor repo pinned `986dd35e0c0c930b90b0cd5886fb066ff7126be0` supplies pair-wave and CAR machinery, not by itself the full adjoint occupied-source identity on this actual changed physical regulator.

## Exact algebraic target of the new interface

Owner `fiber` integrates σ=λ+ξ with auxiliary exponent `−ξ^T C_t ξ/2` and original physical kernel `C_t D`. Its proof computes an explicit gauge-independent constant

`κ_N = body(partialIntegral(subst first (gaussianOn (−onSpin C_t)))) ≠ 0`.

The owner inner proof `t` states the unnormalized two-slot identity on **every** cut and gauge fiber (including singular overlaps):

`fiber(σ_p σ_q) = κ_N B_t(λ_p λ_q + (C_t)_{qp}·1)`.

This uses its exact `berezin_change`, `shear_kernel`, `shear_det`, `pair_average`, `second_integral`, with no inverse of `D`. The unit uses `fiber_raw/raw_one`, the identical named κ. Thus the correct integrated auxiliary numerator and vacuum have the same factor before normalization. Exposing this internal factor avoids an unjustified assertion that two opaque chosen existential witnesses in `fiber_bilinear` and `fiber_average` must be definitionally equal. The earlier checked actual basis phase map gives `λ_t=i λ_o, C_t=−C_o`; both terms of the auxiliary two-slot polynomial transform with minus sign, while the `C_t P_±` label coefficient has the opposite sign. Their product in the chiral source therefore equals the original-basis `C_o P_±` contraction of `pairWithContact`. The previously verified contact sum is exactly −6. The vacuum phase determinant is one. All use the actual `wilsonWeight`, fine gauge `gaugeMeasure`, `fermionLinks`, and middle `cut` of `Paper.Target`. No use of owner ratio-three blocking as a model for the new selected smooth auxiliary history.

The owner's `partition_function` fixes the orientation with nonzero massIntegral and a positive normalized finite functional for IsCutoff. Thus the signed actual Target vacuum does not vanish on admitted cutoff inputs. This finite fact does not establish any uniform in N relative ratio or fitted scalar lower bound.

## Precise still-missing occupied reference bridge

In the original field order, for the actual retained coarse spin sites and physical `D`, let `Π=(1+sgn H)/2`, `Ω_+` the paired filled line for `P_+`, `Ψ(U)` the paired filled line for `Π`, and `X=P_+ J_spin a†+P_- a` the ordered centered row of Words(1). The degree-two and vacuum instances of Words(2)--(3) needed on the *actual* bare phase-converted target are, in the fixed physical orientation, with one nonzero gauge-independent factor `m_N` transporting that orientation:

- `berezin(gaussian(C_o D)) = m_N ⟨Ω_+,Ψ(U)⟩`;
- `berezin(gaussian(C_o D) * pairWithContact(p,q)) = m_N i^2 ⟨Ω_+, X_p X_q Ψ(U)⟩`.

Both must hold undivided, including zero-overlap/saturated fibers. The second uses the exact order of the two slots and sign `i²`; `pairWithContact` is the original-basis polynomial with contact `(C_o)_{qp}`. The source proof in Words supplies these in its natural-language occupied reference convention; the donor code's `anchored/filled/Sea` theorems and CAR alone do **not** mechanically provide their exact equality to this `Paper.Target.berezin` and complete actual fixed-ratio source. A formal occupied bridge must match the actual filled-line orientation, raw-to-centered contact, and common undivided factor, not set the vacuum phase arbitrarily or divide by a fiberwise overlap. To extend through the real marked schedule, one must also establish the exact charged reading and preservation of typed phase on all actual retained columns/reference rows, common selected history/normalization and estimates in #2018 §1. Bare coefficient rank is not the actual analytic `P_w` inverse. The charged owner fiber selection at index divisible by four is only a statement about that actual neutral fiber or any explicitly invariant scalar reading; no false implication that every local truncated graph component is invariant.

For higher products keep all joined sources and canonical diagonal subtractions. Exact individual two-slot identities do not imply independence, multiplication of conditional expectations, or arbitrary coincident Target equality. The actual fixed-period comparison still requires the named quantitative same-history marked-column/source difference estimate. This is the next unresolved input; do not mark Step16/17/18 complete or award points from the finite algebra alone.
