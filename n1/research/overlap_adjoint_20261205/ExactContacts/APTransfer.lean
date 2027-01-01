import ExactContacts.APTree
import ExactContacts.TreeTransfer

/-!
# Denominator lower bound from any uniform gauge price along actual real links
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU2FlatKinetic XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n : ℕ} [NeZero n]
open MeasureTheory XuGap.OriginalMeasure XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1AdmittedPolarityU01 XuGap.MagneticGrid
open Marked
variable {β r : ℝ} {U V : Config n}

theorem ap_actual (V : Config n) (p : Usable r) (a : U ∈ patch 1 r)
    {t : ℝ} (i : t ∈ Icc (1/4:ℝ) 1) :
    dirac (actualWilsonFrame V) U t = overlap (transport V t U) := by
  rw [dirac,ordinary_h V (p.real a i)]
  rfl

omit [NeZero n] in
theorem det_growth (D : Op n) (a : ‖D‖ ≤ 897) :
    ‖D.det‖ ≤ ((897:ℝ)^12)^(n^4) := by
  rw [←pow_mul,←show Fintype.card (Slot n) = 12*n^4 by simp [Slot,Site]; ring]
  exact det_op _ (by norm_num) a

theorem ap_transfer :
    ∃ c : ℝ, 0 < c ∧ ∀ (g : Geometry) (β r L : ℝ), Usable r → 0 < L →
    (∀ t ∈ Icc (1/4:ℝ) 1, ∀ U ∈ patch (1:Config g.n) r,
      L ≤ gaugeDensity β (transport (identityConfig g.n) t U)) →
    L*c^(g.n^4)*r^(9*g.n^4+3) ≤ ‖denominator (n:=g.n) β 0‖ := by
  obtain ⟨c,k,h⟩ := transfer_price (a:=(1/64:ℝ)^12) (B:=(897:ℝ)^12)
    (by positivity) (by positivity)
  refine ⟨c*cubeCost,mul_pos k cubeCost_positive,fun g β r L p b j => ?_⟩
  let V := identityConfig g.n
  have y : ‖slack (actualWilsonFrame V).H‖ ≤ 1023/1024 :=
    actual_slack_admitted 0 V (identity_gauge_positive 0).ne'
  have z := h (actualWilsonFrame V) p y (fun D => D.det) det_differentiable det_growth
    (flat_anchor g) V _ (ap_continuous g.n β) (ap_positive β) L b (by
      intro t i U a
      rw [ap_actual V p a i]
      have f := j t i U a
      exact mul_le_mul f (ap_dominated g.even (b.trans_le f).ne') (norm_nonneg _)
        (b.trans_le f).le)
  exact cancel_tree (pow_pos (NeZero.pos _) _) p.1 (p.2.1.trans (by norm_num))
    k.le b.le (z.trans (ap_tree g.even V β _))

end ExactContacts.Radial
