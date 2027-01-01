import PressureRatio.Weights

/-! At a fixed period the inverse recovers the original coupling, cutoff and energy. Its deficit overhead is uniform even for very small weights. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

theorem undo (g : Input X u) :
    ∃ B : ℝ, ∀ i, ∀ x ∈ Ioo X.lo X.hi, ∀ c H r e,
      (row X (u i)).At x i c H r e → 0 < 1-r ∧
        ∃ h ≤ H+B, X.At x i c h ((r/(1-r))/u i) (e/(1-r)) := by
  obtain ⟨B,k⟩ := sum_bound g.raw
  refine ⟨B, fun i x hx d a f z h => ?_⟩
  have cap (N : ℕ) :
      ((fixed X (u i)).F i N x).re + ((fixed X (u i)).FP i N x).re ≤ Real.exp (B*X.V i) := by
    have s := Ioo_subset_Icc_self hx
    simp only [fixed,tilt,Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im, zero_mul,sub_zero]
    exact le_trans (add_le_add_left
      (mul_le_of_le_one_left (g.raw.real i N x s).2.2.2.1 (g.wt.small i)) _) (k i N x s)
  obtain ⟨p,y,j,t⟩ := invert (fixed_frame g.raw g.high (g.wt.pos i) (g.wt.small i)) hx cap h
  exact ⟨p,y,j,untilt g.raw (u := fun _ => u i) (g.wt.pos i) hx t⟩

theorem row_sign (g : Input X u) (B : ℝ) (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ Ioo X.lo X.hi, ∀ c, StrictMono c →
      ∀ H r e, (row X (u i)).At x i c H r e → H ≤ B → -e ≤ ε := by
  obtain ⟨U,w⟩ := undo g
  filter_upwards [g.sign (B+U) ε p] with i hi
  intro x hx c hc H r e h k
  obtain ⟨pr,y,j,t⟩ := w i x hx c H r e h
  have v := hi x hx c hc _ _ _ t (j.trans (add_le_add_right k _))
  rw [mul_div_cancel₀ _ (g.wt.pos i).ne',← neg_div,
    show 1+r/(1-r) = 1/(1-r) by field_simp,mul_one_div] at v
  exact (div_le_div_iff_of_pos_right pr).mp v

end PressureRatio

#print axioms PressureRatio.undo
#print axioms PressureRatio.row_sign
