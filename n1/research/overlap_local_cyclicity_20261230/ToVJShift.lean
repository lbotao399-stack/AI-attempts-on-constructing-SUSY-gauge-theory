import ToVJTensor

/-! Time translation of compact tensor tests in the original letter coordinates. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords

theorem axis (t : ℝ) : time t = clock t := by
  ext i
  simp [time,clock,EuclideanSpace.single_apply]

theorem tensor_shift {η : ℝ → ℝ} {g : SpaceTest} {f : Test} (a : Tensor η g f)
    (t r : ℝ) :
    spatialSlice r (Deriv.tr (time t) f) = (η (r-t) : ℂ) • g := by
  rw [← a.2]
  ext y
  rw [slice_apply,slice_apply,axis,Deriv.tr,SchwartzMap.compSubConstCLM_apply]
  rw [show clock (r-t) = clock r - clock t from sub_smul _ _ _,add_sub_assoc]

theorem in_slab {η : ℝ → ℝ} {g : SpaceTest} {f : Test} (a : Tensor η g f)
    (t τ : ℝ) (j : ∀ r, η (r-t) ≠ 0 → r ∈ Ioo 0 τ) :
    ∀ x : E4, Deriv.tr (time t) f x ≠ 0 → 0 < x 0 ∧ x 0 < τ := by
  intro x hx
  apply j
  intro z
  have p := tensor_shift a t (x 0)
  rw [z,Complex.ofReal_zero,zero_smul] at p
  have k := congrArg (fun y : SpaceTest => y (fun i => x i.succ)) p
  dsimp only at k
  rw [slice_apply,decompose] at k
  exact hx k

theorem tensor_mean {η : ℝ → ℝ} {g : SpaceTest} {f : Test} (a : Tensor η g f)
    (t τ : ℝ) (j : ∀ r, η (r-t) ≠ 0 → r ∈ Ioo 0 τ)
    (d : ℝ → SpaceTest →ₗ[ℂ] ℂ) :
    (∫ r : ℝ, if 0 < r ∧ r < τ then d r (spatialSlice r (Deriv.tr (time t) f)) else 0) =
      OSInsertion.average (fun r => η (r-t)) (fun r => d r g) := by
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro r
  dsimp only
  by_cases e : 0 < r ∧ r < τ
  · rw [if_pos e,tensor_shift a,map_smul,Complex.coe_smul]
  have y : η (r-t) = 0 := not_not.mp fun z => e (j r z)
  rw [if_neg e,y,zero_smul]

#print axioms GapWords.axis
#print axioms GapWords.tensor_shift
#print axioms GapWords.in_slab
#print axioms GapWords.tensor_mean
end GapWords
