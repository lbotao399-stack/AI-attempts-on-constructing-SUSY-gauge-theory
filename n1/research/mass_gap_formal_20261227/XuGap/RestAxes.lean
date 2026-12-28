import XuGap.SpinDuality

/-!
# An oriented rotation for an arbitrary normalized null direction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {g : Λ} {u v : WeylPair} {x k : Momentum} {E : ℝ}

theorem spinUnit_ray_time (i : Fin 2) : spinRay (spinUnit i) 0 = 1 := by
  fin_cases i <;> simp [spinRay_time,spinUnit,Pi.single_apply]

theorem spinUnit_zero (k : Momentum) :
    ⟪k,spinRay (spinUnit 0)⟫_ℝ = k 0 + k 3 := by
  apply Complex.ofReal_injective
  rw [spinRay_pair]
  simp [spinSymbol,spinUnit,Pi.single_apply]

theorem spinUnit_one (k : Momentum) :
    ⟪k,spinRay (spinUnit 1)⟫_ℝ = k 0 - k 3 := by
  apply Complex.ofReal_injective
  rw [spinRay_pair]
  simp [spinSymbol,spinUnit,Pi.single_apply]

theorem opposite_pair (h : spinRay u 0 = 1) (k : Momentum) :
    ⟪k,spinRay u⟫_ℝ + ⟪k,spinRay (conj (oppositeColumn u))⟫_ℝ = 2*k 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,spinRay_pair,spinRay_pair]
  have e := oppositeColumn_det h
  simp [spinSymbol,oppositeColumn,dottedDet] at e ⊢
  linear_combination 2 * (k 0:ℂ) * e

structure RestAxes (B : SpinKinematics Z.action) (u : WeylPair) where
  lab : spinRay u 0 = 1
  rot : Λ
  align : ∀ i, B.matrix rot (spinAxes u i) = spinUnit i

def SpinKinematics.rest (B : SpinKinematics Z.action) (h : spinRay u 0 = 1) :
    RestAxes B u where
  lab := h
  rot := (B.frame_rotation h).choose⁻¹
  align i := by
    let g := (B.frame_rotation h).choose
    have a : B.matrix g (spinUnit i) = spinAxes u i := (B.frame_rotation h).choose_spec i
    change B.matrix g⁻¹ _ = _
    rw [← a,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

variable (r : RestAxes B u)

theorem RestAxes.time (k : Momentum) : Z.action.onMomenta r.rot k 0 = k 0 := by
  have a := B.pair r.rot k (spinAxes u 0)
  have b := B.pair r.rot k (spinAxes u 1)
  rw [r.align,spinUnit_zero] at a
  rw [r.align,spinUnit_one] at b
  have e := opposite_pair r.lab k
  change ⟪k,spinRay (spinAxes u 0)⟫_ℝ + ⟪k,spinRay (spinAxes u 1)⟫_ℝ = _ at e
  linarith

#print axioms XuGap.spinUnit_ray_time
#print axioms XuGap.spinUnit_zero
#print axioms XuGap.spinUnit_one
#print axioms XuGap.opposite_pair
#print axioms XuGap.RestAxes.time

end XuGap
