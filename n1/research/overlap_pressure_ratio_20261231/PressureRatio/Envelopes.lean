import PressureRatio.Scale

/-! Diagonal version of RealSlopes.real_supplies. Both constants are chosen before the row index. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

theorem supplies (g : Input X u) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ i N, ∀ a : ℝ, 0 < a → a ≤ 2 →
      Nonempty (Envelope X.lo X.hi (rise X.R) (X.R/2) (X.V i) (M+B)
        (normalize M (X.V i) (blend (row X (u i)) i N a))) := by
  obtain ⟨m,bd⟩ := row_sizes g.raw
  obtain ⟨b,one⟩ := panel_points g
  let M := |m| + 2
  refine ⟨M, |b|, by unfold M; positivity, abs_nonneg _, fun i N a ha da => ?_⟩
  obtain ⟨f,v,w⟩ := bd (u i) (g.wt.pos i) (g.wt.small i) i N
  have h := at_row g i
  obtain ⟨y,hy,o,_⟩ := one i N
  have vol := real_vpos h i
  have ve := g.raw.volume_one i
  have mf : DifferentiableOn ℂ (blend (row X (u i)) i N a) (Metric.ball 0 X.R) :=
    v.add ((differentiableOn_const _).mul f)
  refine from_bounds h.lo h.hi h.R vol (abs_nonneg b)
    (by unfold M; positivity) mf ?_ hy ?_ ?_
  · intro z hz
    obtain ⟨d,p⟩ := w z hz
    unfold blend
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have t : 3 ≤ Real.exp ((M-m)*X.V i) := by
      have two : 2 ≤ M-m := by unfold M; linarith [le_abs_self m]
      nlinarith [Real.add_one_le_exp ((M-m)*X.V i)]
    have e : Real.exp (M*X.V i) = Real.exp ((M-m)*X.V i) * Real.exp (m*X.V i) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    linarith [mul_le_mul da d (norm_nonneg _) (by norm_num),
      mul_le_mul_of_nonneg_right t (Real.exp_pos (m*X.V i)).le]
  · rw [real_norm_blend h _ _ ha hy]
    obtain ⟨_,d,p,q,_⟩ := h.real i N y hy
    change Real.exp (-(b * X.V i)) ≤ ‖(row X (u i)).FP i N y‖ at o
    rw [norm_real_pos p q] at o
    refine le_trans ?_ (o.trans (le_add_of_nonneg_right (mul_nonneg ha.le d.le)))
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_abs_self b) vol.le))
  · intro x hx eq
    have := real_blend_pos h i N ha hx
    simp [eq] at this

end PressureRatio

#print axioms PressureRatio.supplies
