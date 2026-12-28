import XuGap.ActualD01HeightBudgetIdentity
namespace XuGap.ActualD01HeightProjectionSum
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualD01SpectralProjection ActualD01PhysicalVariation ActualU1PolaritySpectralU01
variable (r:ActualU1FiniteRegulator)
/-- Sum over DISTINCT positive heights, not over basis labels or multiplicities. -/
theorem low_projection_sum (U:r.gaugeConfig) (q:ℝ) (hq:0≤q):
    (∑ c∈actualHeightSet r U q,heightProjection U c)=lowProjection U q := by
  let V:=energyFrame U
  unfold heightProjection lowProjection energyMask
  change (∑ c∈actualHeightSet r U q,specLinear V (fun i=>if decide (energyEigen U i=c^2) then 1 else 0))=
      specLinear V (fun i=>if decide (0<energyEigen U i∧energyEigen U i≤q^2) then 1 else 0)
  rw [←map_sum]
  apply congrArg (specLinear V)
  funext i
  simp only [Finset.sum_apply,decide_eq_true_eq]
  by_cases h:0<energyEigen U i∧energyEigen U i≤q^2
  · rw [if_pos h]
    let c:=Real.sqrt (energyEigen U i)
    have hc:c^2=energyEigen U i:=Real.sq_sqrt (energy_eigen_nonnegative U i)
    have hcpos:0<c:=Real.sqrt_pos.2 h.1
    have hcq:c≤q:=by nlinarith [sq_nonneg (q-c)]
    have hm:c∈actualHeightSet r U q:=Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hcpos,hcq⟩
    rw [Finset.sum_eq_single c]
    · rw [if_pos hc.symm]
    · intro d hd hdc
      have hdpos:0<d:=(Finset.mem_filter.mp hd).2.1
      have he:energyEigen U i≠d^2:=by intro he; apply hdc; nlinarith
      rw [if_neg he]
    · intro hn; exact (hn hm).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro c hc
    have hp:0<c∧c≤q:=(Finset.mem_filter.mp hc).2
    have he:energyEigen U i≠c^2:=by
      intro he; apply h; rw [he]; constructor <;> nlinarith
    rw [if_neg he]
theorem height_set_mono (U:r.gaugeConfig) (a b:ℝ) (hab:a≤b):
    actualHeightSet r U a⊆actualHeightSet r U b := by
  intro c hc
  have h:=Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨h.1,h.2.1,h.2.2.trans hab⟩
/-- Exact aggregate bin mask with strict lower boundary and closed upper boundary. -/
theorem low_projection_difference (U:r.gaugeConfig) (a b:ℝ) (ha:0≤a) (hab:a≤b):
    lowProjection U b-lowProjection U a=
      ∑ c∈actualHeightSet r U b \ actualHeightSet r U a,heightProjection U c := by
  rw [←low_projection_sum r U b (ha.trans hab),←low_projection_sum r U a ha]
  rw [Finset.sum_sdiff_eq_sub (height_set_mono r U a b hab)]
#print axioms low_projection_sum
#print axioms height_set_mono
#print axioms low_projection_difference
end
end XuGap.ActualD01HeightProjectionSum
