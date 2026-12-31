import ChargeLimit.MixingFitted

/-! The replacement is exact for every insertion at all sufficiently late cutoffs, uniformly in sites and probes. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}
variable {G : ℕ → Cube.Normalizer} {N : ℕ+} {Z : Cube.Normalizer}
variable {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
open Finite Contact

variable {a : Runs}

lemma Valid.eventual (ha : Valid a) (h : Cube.Calibration L G) :
    ∀ᶠ n in atTop, fitted L G a n = family L G 1 (ratio G a) n := by
  have ht : ∀ᶠ n in atTop, ∀ c, Transport.first (a c n) ≠ 0 :=
    eventually_all.mpr fun c => Transport.regular (ha c)
  filter_upwards [ht] with n hn
  funext x μ α
  exact fitted_eq h a α (hn _) x μ

lemma replace {M P : Auxiliary L} {hc : IsCutoff L.c} {R : Factors}
    (he : ∀ᶠ n in atTop, M n = P n) :
    RelativeSmall B L hc R M ↔ RelativeSmall B L hc R P := by
  unfold RelativeSmall
  refine forall_congr' fun p => tendsto_congr' ?_
  filter_upwards [he] with n hn
  simp only [probe,measuredSequence,hn]

theorem transfer (h : Cube.Calibration L G) (hb : BoundedLimit L) (ha : Valid a)
    (ht : Together (ratio G a) r) :
    RelativeSmall B L hb.converges.cutoff (ratio G a) (fitted L G a) ↔
      Passes (column B L hb.converges.cutoff G 1 0)
        (column B L hb.converges.cutoff G 0 1) r :=
  (replace (ha.eventual h)).trans
    (relative_iff h hb.converges.scaling (at_order hb.converges 2) ht)

end ChargeLimit.Mixing
