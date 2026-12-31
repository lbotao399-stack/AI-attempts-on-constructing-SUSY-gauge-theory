import ChargeLimit.WardBarycenter

/-! Taking the real part before imposing the null condition
allows arbitrary positive measures, including non-atomic laws. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}

lemma Mean.real_zero {u : S → ℂ} {c : ℂ} (h : Mean P c u)
    (hp : ∀ᵐ s ∂P, 0 ≤ (u s).re) :
    c.re = 0 ↔ ∀ᵐ s ∂P, (u s).re = 0 := by
  have he : (∫ s, (u s).re ∂P) = c.re :=
    (integral_re h.integrable).trans (congrArg Complex.re h.eq.symm)
  rw [← he]
  exact integral_eq_zero_iff_of_nonneg_ae hp h.integrable.re

theorem no_cancellation (ha : Averages P R D 2) (hw : ∀ᵐ s ∂P, IsWightman (R s))
    (z y : ℂ) (α : Fin 4) (hg : Early t g) :
    (score D z y α t g).re = 0 ↔ ∀ᵐ s ∂P, (score (sector (R s)) z y α t g).re = 0 :=
  (score_mean ha z y α hg).real_zero (hw.mono fun _ W => score_nonneg W z y α hg)

theorem mean_nonneg (ha : Averages P R D 2) (hw : ∀ᵐ s ∂P, IsWightman (R s))
    (z y : ℂ) (α : Fin 4) (hg : Early t g) : 0 ≤ (score D z y α t g).re := by
  have h := score_mean ha z y α hg
  rw [h.eq]
  refine le_of_le_of_eq ?_ (integral_re h.integrable)
  exact integral_nonneg_of_ae (hw.mono fun _ W => score_nonneg W z y α hg)

theorem mean_mixed_zero (ha : Averages P R D 2) (hw : ∀ᵐ s ∂P, IsWightman (R s))
    (hc : ∀ᵐ s ∂P, conserved (R s) z y) (α : Fin 4) (a : Paper.Field)
    (hf : Late t f) (hg : Early t g) :
    mixed D z y α a f g = 0 := by
  rw [(mixed_mean ha z y α a hf hg).eq]
  apply integral_eq_zero_of_ae
  filter_upwards [hw,hc] with s W hs
  exact mixed_zero W hs α a hf hg

end ChargeLimit.LatticeWard
