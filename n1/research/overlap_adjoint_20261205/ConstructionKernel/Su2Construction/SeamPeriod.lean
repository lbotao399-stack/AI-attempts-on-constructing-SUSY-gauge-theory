import Su2Construction.SeamForm

/-! Once a face can be nonzero only on the two relevant seams,
its value there equals its coordinate period. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

variable {n : ℕ} [NeZero n]

theorem leave_seam (x : Site n) (μ : Fin 4) (hx : (coord x μ).val + 1 = n)
    {k : ℕ} (hk : k ∈ Finset.range n) (hn : k ≠ 0) :
    (coord (((advancePerm μ)^k) x) μ).val + 1 < n := by
  rw [coord_advancePow,Nat.mod_eq_sub_mod (by omega : (coord x μ).val + k ≥ n)]
  rw [Finset.mem_range] at hk
  rw [Nat.mod_eq_of_lt (by omega : (coord x μ).val + k - n < n)]
  omega

variable (B : Site n → Fin 4 → Fin 4 → ZMod 2)

theorem seam_period (hb : closedBackground B) (hs : onSeams B Finset.univ)
    (x : Site n) (μ ν : Fin 4) (hx : (coord x μ).val + 1 = n)
    (hy : (coord x ν).val + 1 = n) :
    period B x μ ν = B x μ ν := by
  by_cases e : μ = ν
  · subst ν
    simp [period,hb.1]
  have hz : 0 ∈ Finset.range n := Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold period
  rw [Finset.sum_eq_single_of_mem 0 hz]
  · rw [Finset.sum_eq_single_of_mem 0 hz]
    · rfl
    intro j hj hne
    simp only [pow_zero,Equiv.Perm.one_apply]
    rw [hb.2.1,hs ν (Finset.mem_univ ν) _ _ (leave_seam x ν hy hj hne),neg_zero]
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j _
    apply hs μ (Finset.mem_univ μ)
    apply leave_seam _ μ _ hi hne
    rwa [transverse_coordinate _ ν μ (Ne.symm e)]

theorem seam_normal (hb : closedBackground B) (hs : onSeams B Finset.univ) :
    B = sheet n (period B 0) := by
  funext x μ ν
  unfold sheet
  split
  · next h =>
      rw [← period_origin B hb x,seam_period B hb hs x μ ν h.1 h.2]
  · next h =>
      by_cases e : (coord x μ).val + 1 < n
      · exact hs μ (Finset.mem_univ μ) x ν e
      have hv := (coord x μ).isLt
      have hw := (coord x ν).isLt
      rw [hb.2.1,hs ν (Finset.mem_univ ν) x μ (by omega),neg_zero]

theorem normal_form (hb : closedBackground B) :
    ∃ η : Link n → ZMod 2, B + coboundary η = sheet n (period B 0) := by
  obtain ⟨η,hη⟩ := seam_form B hb Finset.univ
  have he := seam_normal _ (shift_closed B η hb) hη
  have hp : period (B + coboundary η) 0 = period B 0 := funext fun μ => funext (shift_period B η 0 μ)
  rw [hp] at he
  exact ⟨η,he⟩

theorem same_flux (C : Site n → Fin 4 → Fin 4 → ZMod 2)
    (hb : closedBackground B) (hc : closedBackground C) :
    period B 0 = period C 0 ↔ ∃ η : Link n → ZMod 2, B + coboundary η = C := by
  constructor
  · intro h
    obtain ⟨η,e⟩ := normal_form B hb
    obtain ⟨ξ,f⟩ := normal_form C hc
    refine ⟨η + -ξ,?_⟩
    rw [coboundary_add,coboundary_neg,← add_assoc,e,h,← f,add_neg_cancel_right]
  · rintro ⟨η,rfl⟩
    exact (funext fun μ => funext (shift_period B η 0 μ)).symm

end XuGap.Su2Construction
end
