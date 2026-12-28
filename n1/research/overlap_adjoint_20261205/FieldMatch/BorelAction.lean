import JointMeasure

/-!
# A bounded operator commuting with translations commutes with Borel readings

Use equality of the two diagonal spectral measures of v ± A v for
skew-adjoint A. Two choices of A recover an arbitrary bounded operator.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5400

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)

omit [CompleteSpace H] in
theorem diagonal_equal {A B : H →L[ℂ] H} (h : ∀ v, ⟪v,A v⟫_ℂ = ⟪v,B v⟫_ℂ) : A = B := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  have a := h (w+v)
  have b := h (w+Complex.I • v)
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_I,h w,h v] at a b
  apply (mul_right_cancel₀ Complex.I_ne_zero)
  linear_combination (Complex.I / 2) * a + b / 2

theorem skew_borel (same : q.physical = Z₀.fields.susy) {A : H →L[ℂ] H}
    (h : ∀ (x : Momentum) (v : H), ⟪A v,J.move x v⟫_ℂ + ⟪v,J.move x (A v)⟫_ℂ = 0)
    {f : FourMomentum → ℂ} (hf : BoundedSymbol f) (v : H) :
    ⟪A v,J.read f v⟫_ℂ + ⟪v,J.read f (A v)⟫_ℂ = 0 := by
  have e : J.μ (v+A v) = J.μ (v-A v) := by
    apply vector_unique (P := P) q same
    intro x
    simp only [map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right]
    linear_combination 2 * h x v
  have a : ⟪v+A v,J.read f (v+A v)⟫_ℂ = ⟪v-A v,J.read f (v-A v)⟫_ℂ := by
    rw [J.measure hf,J.measure hf,e]
  simp only [map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right] at a
  linear_combination a / 2

theorem adjoint_move {T : H →L[ℂ] H} (h : ∀ x, Commute T (J.move x)) (x : Momentum) :
    Commute (ContinuousLinearMap.adjoint T) (J.move x) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  have e (a b : H) : ⟪a,J.move x b⟫_ℂ = ⟪J.move (-x) a,b⟫_ℂ := by
    rw [J.move_inner,neg_neg]
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right,e]
  rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,(h _).eq]

theorem read_commutes (same : q.physical = Z₀.fields.susy) {T : H →L[ℂ] H}
    (h : ∀ x, Commute T (J.move x)) {f : FourMomentum → ℂ} (hf : BoundedSymbol f) :
    Commute T (J.read f) := by
  let U := ContinuousLinearMap.adjoint T
  have r (x : Momentum) (v : H) : ⟪T v,J.move x v⟫_ℂ = ⟪v,J.move x (U v)⟫_ℂ := by
    unfold U
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.mul_apply,
      (adjoint_move h x).eq,ContinuousLinearMap.mul_apply]
  have s' (x : Momentum) (v : H) : ⟪U v,J.move x v⟫_ℂ = ⟪v,J.move x (T v)⟫_ℂ := by
    unfold U
    rw [ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.mul_apply,
      (h x).eq,ContinuousLinearMap.mul_apply]
  apply diagonal_equal
  intro v
  have a := skew_borel (P := P) q same (A := T - U) (by
    intro x y
    simp only [ContinuousLinearMap.sub_apply,map_sub,inner_sub_left,inner_sub_right,r,s']
    ring) hf v
  have b := skew_borel (P := P) q same (A := Complex.I • (T + U)) (by
    intro x y
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,map_add,map_smul,
      inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_I,r,s']
    ring) hf v
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    map_add,map_sub,map_smul,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
    inner_smul_left,inner_smul_right,Complex.conj_I] at a b
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left]
  change ⟪U v,J.read f v⟫_ℂ = _
  apply (mul_right_cancel₀ Complex.I_ne_zero)
  linear_combination (-Complex.I / 2) * a - b / 2

#print axioms XuGap.EnergyUnits.diagonal_equal
#print axioms XuGap.EnergyUnits.skew_borel
#print axioms XuGap.EnergyUnits.adjoint_move
#print axioms XuGap.EnergyUnits.read_commutes
end EnergyUnits
end XuGap
