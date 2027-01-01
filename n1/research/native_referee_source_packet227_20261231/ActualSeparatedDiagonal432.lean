import ActualCalibrationBumps432
import ActualSeparatedRGSweep432

/-! Evaluated Products §5 cross-group contact vanishes exactly.
For the actual separated calibration profiles, every finite normal
or tangential Taylor derivative remains supported in its original
cell. Thus every common-root field/scalar diagonal lift is zero,
prior to any limit, on the literal q-reference input. -/
namespace ChargeCalibration
open LatticeGap LatticeDag GoT Set
open scoped BigOperators
noncomputable section

theorem all_profile_support (D : List (Fin 4)) (f : Test) :
    tsupport (profile D f) ⊆ tsupport f := by
  induction D with
  | nil => exact Subset.rfl
  | cons μ D ih =>
    change tsupport (profile [μ] (profile D f)) ⊆ tsupport f
    exact (ordinary_profile_support μ (profile D f)).trans ih

theorem profile_zero_outside (D : List (Fin 4)) (f : Test) (x : E4)
    (hx : x ∉ tsupport f) : profile D f x=0 := by
  by_contra h
  exact hx (all_profile_support D f (subset_closure h))

/-- One common root cannot read two disjoint cells, even after
arbitrary finite ordinary profile derivatives. -/
theorem two_profile_diagonal_zero (D E : List (Fin 4)) (f g : Test)
    (h : Disjoint (tsupport f) (tsupport g)) (x : E4) :
    profile D f x * profile E g x=0 := by
  by_cases hx : x∈tsupport f
  · rw [profile_zero_outside E g x (fun hy => Set.disjoint_left.mp h hx hy),mul_zero]
  · rw [profile_zero_outside D f x hx,zero_mul]

/-- In a multi-label diagonal lift the derivative allocation can be
arbitrary and can vary term by term. Root factors, field coefficients,
and the finite scalar projection all multiply the literal zero. -/
theorem finite_diagonal_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Test) (D : ι → List (Fin 4)) (i j : ι)
    (hij : i≠j) (h : Disjoint (tsupport (f i)) (tsupport (f j))) (x : E4) :
    (∏ i, profile (D i) (f i) x)=0 := by
  have ht := two_profile_diagonal_zero (D i) (D j) (f i) (f j) h x
  rcases mul_eq_zero.mp ht with hi|hj
  · exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  · exact Finset.prod_eq_zero (Finset.mem_univ j) hj

/-- Literal evaluated coincident contact with any finite tensor
coefficient in the actual native raw observation algebra. This is
a stronger pointwise statement than a correlation equal to zero. -/
theorem evaluated_field_lift_zero {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] {n : ℕ} (f : ι → Test) (D : α → ι → List (Fin 4))
    (i j : ι) (hij : i≠j) (h : Disjoint (tsupport (f i)) (tsupport (f j)))
    (x : E4) (C : α → Obs n) :
    (∑ a, (∏ i, profile (D a i) (f i) x) • C a)=0 := by
  apply Finset.sum_eq_zero
  intro a _
  rw [finite_diagonal_zero f (D a) i j hij h x,zero_smul]

theorem evaluated_scalar_lift_zero {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] (f : ι → Test) (D : α → ι → List (Fin 4))
    (i j : ι) (hij : i≠j) (h : Disjoint (tsupport (f i)) (tsupport (f j)))
    (x : E4) (C : α → ℂ) :
    (∑ a, (∏ i, profile (D a i) (f i) x) * C a)=0 := by
  apply Finset.sum_eq_zero
  intro a _
  rw [finite_diagonal_zero f (D a) i j hij h x,zero_mul]

end
end ChargeCalibration

#print axioms ChargeCalibration.all_profile_support
#print axioms ChargeCalibration.finite_diagonal_zero
#print axioms ChargeCalibration.evaluated_field_lift_zero
#print axioms ChargeCalibration.evaluated_scalar_lift_zero
