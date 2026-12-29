import D4Bridge.AdditionalDamping

/-! The integer-cut error tolerates an exponentially small multiple of one local coefficient with one damping order and rate for all integer cuts. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


variable {M : ℝ → ℝ → H →L[ℂ] H} {K K' : ℝ → V} {f : ℝ → ℂ}

theorem relax_decay {x b δ ε t : ℝ} (h : x ≤ b * Real.exp (-δ*t))
    (he : ε ≤ δ) (ht : 0 ≤ t) : x ≤ |b| * Real.exp (-ε*t) := by
  refine (h.trans (mul_le_mul_of_nonneg_right (le_abs_self b) (Real.exp_pos _).le)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) ht)) (abs_nonneg _)

theorem residual_sub (C : MultipletChart Z F) (M : ℝ → ℝ → H →L[ℂ] H)
    (K : ℝ → V) (f : ℝ → ℂ) (x : V) (l n : ℕ) (t : ℝ) :
    J.dampedCut l (C.residual M (fun z => K z - f z • x) t) n =
      J.dampedCut l (C.residual M K t) n + f t • J.dampedCut l (C.full x) n := by
  simp only [JointSpectrum.dampedCut,MultipletChart.residual,Pi.sub_apply,map_sub,
    map_smul,Pi.smul_apply]
  abel

theorem cut_perturbation (h : CutRemainder C M K) (a : exponentialTail f) (x : V) :
    CutRemainder C M (fun t => K t - f t • x) := by
  obtain ⟨m,b,δ,hd,h⟩ := h
  obtain ⟨b',δ',hd',a⟩ := a
  obtain ⟨k,c,_,hk⟩ := damped_local C x
  refine ⟨max m k,|b| + |b'| * c,min δ δ',lt_min hd hd',?_⟩
  filter_upwards [h,a,eventually_ge_atTop (0:ℝ)] with t ht ha ht₀
  intro n
  rw [residual_sub,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (larger_order J (le_max_left m k) _ _).trans
      (relax_decay (ht n) (min_le_left _ _) ht₀)
  · rw [mul_right_comm |b'|]
    refine (norm_smul_le (f t) (J.dampedCut (max m k) (C.full x) n)).trans ?_
    exact mul_le_mul (relax_decay ha (min_le_right _ _) ht₀)
      ((larger_order J (le_max_right m k) _ _).trans (hk n)) (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

#print axioms XuGap.NativeSchwartz.relax_decay
#print axioms XuGap.NativeSchwartz.residual_sub
#print axioms XuGap.NativeSchwartz.cut_perturbation
end XuGap.NativeSchwartz
