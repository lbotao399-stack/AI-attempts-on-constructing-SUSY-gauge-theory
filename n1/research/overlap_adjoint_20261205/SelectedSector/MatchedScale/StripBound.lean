import SelectedSector.StripArgument

/-! Division periods §3. Keep both boundary exponents and the
volume inside the three lines interpolation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open Metric Complex.HadamardThreeLines

theorem strip_bound (f : ℂ → ℂ) {A M V v : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ Real.exp (M * V))
    (ha : ∀ y ∈ Icc (-(1/8):ℝ) (1/8), ‖f y‖ ≤ Real.exp (-A * V))
    (hv : v ∈ Icc 0 (Real.log 4)) (hp : 0 ≤ V) (hs : 0 ≤ M+A) :
    ‖f (stripArgument v)‖ ≤ Real.exp ((M-(1-Real.log 4/Real.log 7)*(M+A))*V) := by
  have h₇ : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have h₄ : Real.log 4 ≤ Real.log 7 := Real.log_le_log (by norm_num) (by norm_num)
  have maps : MapsTo stripArgument (verticalClosedStrip 0 (Real.log 7)) (ball 0 1) :=
    fun _ hz => mem_ball_zero_iff.mpr (strip_interior hz)
  have hg : DifferentiableOn ℂ (f ∘ stripArgument) (verticalClosedStrip 0 (Real.log 7)) :=
    hf.comp (by unfold stripArgument; fun_prop) maps
  have hd : DiffContOnCl ℂ (f ∘ stripArgument) (verticalStrip 0 (Real.log 7)) := by
    refine ⟨hg.mono (preimage_mono Ioo_subset_Icc_self),?_⟩
    rw [verticalStrip,Complex.closure_preimage_re,closure_Ioo h₇.ne]
    exact hg.continuousOn
  have hb : BddAbove ((norm ∘ (f ∘ stripArgument)) '' verticalClosedStrip 0 (Real.log 7)) := by
    refine ⟨Real.exp (M*V),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hm _ (maps hz)
  have hz : (v:ℂ) ∈ verticalClosedStrip 0 (Real.log 7) := ⟨hv.1,hv.2.trans h₄⟩
  have h := norm_le_interp_of_mem_verticalClosedStrip' (a := Real.exp (-A*V))
      (b := Real.exp (M*V)) h₇ hz hd hb (by
        intro z h
        obtain ⟨y,hy,he⟩ := strip_left (z := z) h
        exact show ‖f (stripArgument z)‖ ≤ _ from he.symm ▸ ha y hy)
      (fun z h => hm _ (maps (show z ∈ verticalClosedStrip 0 (Real.log 7) from
        ⟨h₇.le.trans_eq (show z.re = Real.log 7 from h).symm,(show z.re = Real.log 7 from h).le⟩)))
  refine h.trans ?_
  rw [Complex.ofReal_re,sub_zero,sub_zero,← Real.exp_mul,← Real.exp_mul,← Real.exp_add,
    Real.exp_le_exp]
  have e := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hv.2 h₇.le) (mul_nonneg hs hp)
  linarith only [e]

#print axioms XuGap.SelectedSector.strip_bound
end XuGap.SelectedSector
