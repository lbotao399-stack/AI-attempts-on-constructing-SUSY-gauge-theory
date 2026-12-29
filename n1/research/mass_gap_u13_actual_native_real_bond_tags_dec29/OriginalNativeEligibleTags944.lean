import Mathlib

/-! Original primary §7.1 shared axial-root eligibility and conditional
sample choices: distinct physical alternatives retain their labels even
when they have identical predictor output. -/
namespace XuGap
open scoped BigOperators
open MeasureTheory
noncomputable section
variable {Ω τ:Type} [MeasurableSpace Ω] [Fintype τ]

def originalEligibleWeight944 (good:Ω→τ→Prop) [∀ U t,Decidable (good U t)]
    (U:Ω) (t:τ):ℝ:=
  if good U t then ((Finset.univ.filter (good U)).card:ℝ)⁻¹ else 0

omit [MeasurableSpace Ω] in
theorem originalEligibleWeightNonneg944 (good:Ω→τ→Prop) [∀ U t,Decidable (good U t)]
    (U:Ω) (t:τ):0≤originalEligibleWeight944 good U t:=by
  unfold originalEligibleWeight944
  split <;> positivity

omit [MeasurableSpace Ω] in
theorem originalEligibleWeightUnit944 (good:Ω→τ→Prop) [∀ U t,Decidable (good U t)]
    (U:Ω) (hne:∃ t,good U t):∑ t,originalEligibleWeight944 good U t=1:=by
  have hc:0<(Finset.univ.filter (good U)).card:=by
    obtain ⟨t,ht⟩:=hne
    exact Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  unfold originalEligibleWeight944
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc.ne')]

theorem originalEligibleWeightMeasurable944 (good:Ω→τ→Prop) [∀ U t,Decidable (good U t)]
    (h:∀ t,MeasurableSet {U|good U t}) (t:τ):Measurable (fun U=>originalEligibleWeight944 good U t):=by
  have heq:∀ U,((Finset.univ.filter (good U)).card:ℝ)=∑ t:τ,if good U t then 1 else 0:=by
    intro U
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold originalEligibleWeight944
  simp_rw [heq]
  refine Measurable.ite (h t) ?_ measurable_const
  apply Measurable.inv
  apply Finset.measurable_sum
  intro t _
  exact Measurable.ite (h t) measurable_const measurable_const

/-- On the deterministic minimizing branch the reference tag is ignored;
on failure the true eligible conditional law is used. -/
def originalSharedBranch944 (ok:Ω→Prop) [∀ U,Decidable (ok U)]
    (ref:τ→ℝ) (fail:Ω→τ→ℝ) (U:Ω) (t:τ):ℝ:=
  if ok U then ref t else fail U t

omit [MeasurableSpace Ω] in
theorem originalSharedBranchUnit944 (ok:Ω→Prop) [∀ U,Decidable (ok U)]
    (ref:τ→ℝ) (fail:Ω→τ→ℝ) (href:∑ t,ref t=1) (hf:∀ U,¬ok U→∑ t,fail U t=1)
    (U:Ω):∑ t,originalSharedBranch944 ok ref fail U t=1:=by
  unfold originalSharedBranch944
  by_cases h:ok U
  · simpa [h] using href
  · simpa [h] using hf U h

omit [Fintype τ] in
theorem originalSharedBranchMeasurable944 (ok:Ω→Prop) [∀ U,Decidable (ok U)]
    (ref:τ→ℝ) (fail:Ω→τ→ℝ) (hok:MeasurableSet {U|ok U})
    (hf:∀ t,Measurable (fun U=>fail U t)) (t:τ):
    Measurable (fun U=>originalSharedBranch944 ok ref fail U t):=by
  unfold originalSharedBranch944
  exact Measurable.ite hok measurable_const (hf t)

#print axioms originalEligibleWeightNonneg944
#print axioms originalEligibleWeightUnit944
#print axioms originalEligibleWeightMeasurable944
#print axioms originalSharedBranchUnit944
#print axioms originalSharedBranchMeasurable944
end
end XuGap
