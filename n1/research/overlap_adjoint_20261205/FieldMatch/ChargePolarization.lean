import ChargeFormDomain

/-!
# Arbitrary complex Weyl polarizations on the smooth sector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

variable (q : Charges g e) (z w : ℂ)

def chiralOp : Ops D :=
  ⟨z • q.physical.Q 0 + w • q.physical.Q 1,
    conj z • q.physical.bar 0 + conj w • q.physical.bar 1,fun x y => by
      simp only [LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,inner_add_right,
        inner_smul_left,inner_smul_right,q.physical.adj]⟩

theorem chiral_dagger :
    (chiralOp q z w).dagger.act = conj z • q.physical.bar 0 + conj w • q.physical.bar 1 := by
  apply (chiralOp q z w).pair.unique
  intro x y
  change ⟪(z • q.physical.Q 0 + w • q.physical.Q 1) x,y⟫_ℂ = _
  simp only [LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,q.physical.adj]

theorem chiral_energy : reducesEnergy s (chiralOp q z w) := by
  intro r h x
  have a (i) : s.P r (q.physical.Q i x) =
      (q.physical.Q i (s.cut.core h x) : H) := Q_energy q i r h x
  change s.P r ((z • q.physical.Q 0 + w • q.physical.Q 1) x) =
    ((z • q.physical.Q 0 + w • q.physical.Q 1) (s.cut.core h x):H)
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,
    Submodule.coe_smul,map_add,map_smul,a]

theorem reflected_energy : reducesEnergy s (chiralOp q z w).dagger := by
  intro r h x
  have a (i) : s.P r (q.physical.bar i x) =
      (q.physical.bar i (s.cut.core h x) : H) := bar_energy q i r h x
  rw [chiral_dagger]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,
    Submodule.coe_smul,map_add,map_smul,a]

theorem chiral_nil : (chiralOp q z w).act * (chiralOp q z w).act = 0 := by
  have d (i) : q.physical.Q i * q.physical.Q i = 0 := by
    have h := q.physical.qq i i
    rw [← two_smul ℂ,smul_eq_zero] at h
    exact h.resolve_left two_ne_zero
  let Q := q.physical.Q
  change (z • Q 0 + w • Q 1) * (z • Q 0 + w • Q 1) = 0
  simp only [Q,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,d,
    smul_zero,zero_add,add_zero]
  rw [mul_comm w z,← smul_add,q.physical.qq,smul_zero]

theorem polar_sum (x : D) :
    (q.realOp z w).act x = (chiralOp q z w).act x + (chiralOp q z w).dagger.act x := by
  rw [chiral_dagger]
  rfl

theorem polar_norm (x : D) :
    ‖(q.realOp z w).act x‖^2 =
      ‖(chiralOp q z w).act x‖^2 + ‖(chiralOp q z w).dagger.act x‖^2 := by
  have k : ⟪(chiralOp q z w).act x,(chiralOp q z w).dagger.act x⟫_ℂ = 0 := by
    rw [← (chiralOp q z w).pair,← Module.End.mul_apply,chiral_nil,LinearMap.zero_apply,
      inner_zero_left]
  rw [polar_sum,norm_add_sq (𝕜 := ℂ),k]
  simp

#print axioms XuGap.EnergyUnits.chiral_dagger
#print axioms XuGap.EnergyUnits.chiral_energy
#print axioms XuGap.EnergyUnits.reflected_energy
#print axioms XuGap.EnergyUnits.chiral_nil
#print axioms XuGap.EnergyUnits.polar_sum
#print axioms XuGap.EnergyUnits.polar_norm

end EnergyUnits
end XuGap
