import XuGap.WardQuotient

/-!
# A finite family of separating observations

Compactness of the unit sphere selects the observations before
any smoothing parameter or lattice cutoff is chosen.
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {V W E Y D : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
variable {ι : Type} (a : ι → W →L[ℂ] ℂ)

def witnessRead (s : Finset ι) : W →L[ℂ] (s → ℂ) :=
  ContinuousLinearMap.pi fun j => a j

theorem finite_witnesses [FiniteDimensional ℂ W]
    (h : ∀ w, (∀ j, a j w = 0) → w = 0) :
    ∃ s : Finset ι, Function.Injective (witnessRead a s) := by
  classical
  letI := FiniteDimensional.proper ℂ W
  let U : ι → Set W := fun j => {w | a j w ≠ 0}
  have openU (j : ι) : IsOpen (U j) := isOpen_ne_fun (a j).continuous continuous_const
  have cover : Metric.sphere (0:W) 1 ⊆ ⋃ j, U j := by
    intro w hw
    apply Set.mem_iUnion.mpr
    by_contra! hn
    have z := h w fun j => not_not.mp (show ¬ a j w ≠ 0 from hn j)
    rw [Metric.mem_sphere,dist_zero_right,z,norm_zero] at hw
    exact zero_ne_one hw
  obtain ⟨s,b⟩ := (isCompact_sphere (0:W) 1).elim_finite_subcover U openU cover
  refine ⟨s,fun x y he => ?_⟩
  by_contra hxy
  have nz := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have one : (↑(‖x-y‖⁻¹) : ℂ) • (x-y) ∈ Metric.sphere (0:W) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr nz),inv_mul_cancel₀ nz.ne']
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (b one)
  obtain ⟨js,hjs⟩ := Set.mem_iUnion.mp hj
  have u : a j x = a j y := congrFun he ⟨j,js⟩
  apply hjs
  rw [map_smul,map_sub,u,sub_self,smul_zero]

#print axioms XuGap.finite_witnesses
end XuGap
