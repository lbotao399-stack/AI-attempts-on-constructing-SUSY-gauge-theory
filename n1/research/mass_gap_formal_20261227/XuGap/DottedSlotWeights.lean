import XuGap.PhysicalPointAxes

/-!
# Weights of the individual monomials of a purely dotted tensor
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u : WeylPair} (hu : spinRay u 0 = 1)

def dottedPower (n : ℕ) (y : WeylPair) : SpinSlots 1 (n+1) :=
  fun j => (y 0)^(n-j.2.val) * (y 1)^j.2.val

theorem dottedPower_scale (n : ℕ) (y : WeylPair) (c : ℂ) :
    dottedPower n (c • y) = c^n • dottedPower n y := by
  funext i
  exact spin_scale n i.2 c y

theorem dottedPower_line (n : ℕ) (z : ℂ) :
    dottedPower n (conj (spinLine z)) = extremal 1 (n+1) z := by
  funext j
  have h : j.1.val = 0 := by omega
  simp [dottedPower,spinLine,extremal,h]

def dottedWeight (n : ℕ) (i : Fin (n+1)) : ℝ :=
  (n:ℝ)/2 - i.val

def weightSlots (n : ℕ) (t : ℝ) : Module.End ℂ (SpinSlots 1 (n+1)) :=
  LinearMap.pi fun i => (Real.exp (t * dottedWeight n i.2) : ℂ) •
    LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 × Fin (n+1) => ℂ) i

theorem weightSlots_apply (n : ℕ) (t : ℝ) (v : SpinSlots 1 (n+1)) (i : Fin 1 × Fin (n+1)) :
    weightSlots n t v i = (Real.exp (t * dottedWeight n i.2) : ℂ) * v i := rfl

variable (B) in
theorem SpinKinematics.inverse_dotted (t : ℝ) (y : WeylPair) (i : Fin 2) :
    dottedMap (B.matrix (B.longitudinal t)⁻¹) y i =
      (Real.exp (t * entryWeight i) : ℂ) * y i := by
  have h : dottedMap (B.matrix (B.longitudinal t)⁻¹) y =
      y 0 • (Real.exp (t*entryWeight 0) : ℂ) • spinUnit 0 +
      y 1 • (Real.exp (t*entryWeight 1) : ℂ) • spinUnit 1 := by
    conv_lhs => rw [← spinUnit_expansion y]
    simp only [map_add,map_smul,dottedMap_unit,B.inverse_column,conj_real_smul,spinUnit_real]
  rw [h]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp [spinUnit,Pi.single_apply,mul_comm]
  simp [spinUnit,Pi.single_apply,mul_comm]

variable (B) in
theorem SpinKinematics.inverse_power (n : ℕ) (t : ℝ) (y : WeylPair) :
    dottedPower n (dottedMap (B.matrix (B.longitudinal t)⁻¹) y) =
      weightSlots n t (dottedPower n y) := by
  funext i
  rw [weightSlots_apply]
  simp only [dottedPower,B.inverse_dotted,mul_pow]
  rw [mul_mul_mul_comm,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Real.exp_nat_mul,← Real.exp_nat_mul,← Complex.ofReal_mul,← Real.exp_add]
  have e : (↑(n - i.2.val) : ℝ) * (t * entryWeight 0) +
      ↑i.2.val * (t * entryWeight 1) = t * dottedWeight n i.2 := by
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp i.2.isLt)]
    simp [entryWeight,dottedWeight]
    ring
  rw [e]

#print axioms XuGap.dottedPower_scale
#print axioms XuGap.dottedPower_line
#print axioms XuGap.weightSlots_apply
#print axioms XuGap.SpinKinematics.inverse_dotted
#print axioms XuGap.SpinKinematics.inverse_power

end XuGap
