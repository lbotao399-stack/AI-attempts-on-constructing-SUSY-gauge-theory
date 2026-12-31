import ChargeLimit.WardSignal

/-! A one-sided, recurrent scalar criterion on the original
measure. Individual regulators need not obey any sign inequality.
The subsequence can vary with the test and threshold. -/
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
variable {A : ℕ → Coefficients}

def Recurrent (x : ℕ → ℝ) :=
  ∀ ε > (0:ℝ), ∃ᶠ n in atTop, x n < ε

theorem recurrent_iff {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a))
    (ha : 0 ≤ a) : Recurrent x ↔ a = 0 := by
  constructor
  · intro h
    by_contra hn
    have hp := lt_of_le_of_ne ha (Ne.symm hn)
    have hh := h (a/2) (half_pos hp)
    exact (not_le.mpr (half_lt_self hp)) (le_of_tendsto_of_frequently hx
      (hh.mono fun _ hi => hi.le))
  rintro rfl ε hε
  exact (hx.eventually (gt_mem_nhds hε)).frequently

def Small (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c) (A : ℕ → Coefficients) :=
  ∀ (α : Component) (i : Address B), Recurrent (signal L hc A α.val (window B i))

theorem test_iff (B : TestFamily) (hl : L.Scaling) (ht : ConvergesAt L D 2)
    (ha : Approaches A (euclideanRows z y)) (hm : Averages P R D 2)
    (hw : ∀ᵐ s ∂P, IsWightman (R s)) :
    Small B L hl.cutoff A ↔ ∀ᵐ s ∂P, conserved (R s) z y := by
  rw [← reflected_mean B hm hw]
  exact forall_congr' fun α => forall_congr' fun i =>
    recurrent_iff (signal_limit hl ht ha α.val (window B i))
      (mean_nonneg hm hw z y α.val (window B i).early)

theorem test_one (B : TestFamily) (hl : L.Scaling) (ht : ConvergesAt L (sector T) 2)
    (ha : Approaches A (euclideanRows z y)) (W : IsWightman T) :
    Small B L hl.cutoff A ↔ conserved T z y := by
  rw [← reflected B W]
  exact forall_congr' fun α => forall_congr' fun i =>
    recurrent_iff (signal_limit hl ht ha α.val (window B i))
      (score_nonneg W z y α.val (window B i).early)

end ChargeLimit.LatticeWard
