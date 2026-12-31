import ChargeLimit.BornRatio
import ChargeLimit.ActiveTile

/-! A nonzero connected bilinear signal prevents the coefficient
vector from vanishing. The witness then fixes its projective class. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical LatticeWard
variable {R : QuantumTheory} {q : 𝓢(Points 2,ℂ)} {z y t : ℂ}
variable {A B : Supersymmetry R}

lemma active_coefficients (W : IsWightman R) (hi : Physical.Connected (kin W))
    (A : Supersymmetry R) (hz : A.z = 0) (hy : A.y = 0) : False := by
  obtain ⟨α,hα⟩ := Wick.active W A hi
  apply hα
  change R.supercurrent A.z A.y 3 (Fin.castAdd 2 α) _ = 0
  simp [QuantumTheory.supercurrent,hz,hy]

lemma Witness.supercharge (h : Witness (sector R) q) (W : IsWightman R)
    (A : Supersymmetry R) :
    A.y = A.z * ratio (sector R) q :=
  h.forced ((two_point_iff W _ _).mpr A.conserved)

theorem Witness.nonzero (h : Witness (sector R) q) (W : IsWightman R)
    (hi : Physical.Connected (kin W)) (A : Supersymmetry R) : A.z ≠ 0 := by
  intro he
  exact active_coefficients W hi A he (by rw [h.supercharge W A,he,zero_mul])

lemma Witness.parallel (h : Witness (sector R) q) (W : IsWightman R)
    (hi : Physical.Connected (kin W)) (A B : Supersymmetry R) :
    ∃ t : ℂ, B.z = t * A.z ∧ B.y = t * A.y := by
  let t := B.z / A.z
  have hz : B.z = t * A.z := (div_mul_cancel₀ _ (h.nonzero W hi A)).symm
  exact ⟨t,hz,by rw [h.supercharge W B,h.supercharge W A,hz,mul_assoc]⟩

lemma current_scale (R : QuantumTheory) (t z y : ℂ) (μ α : Fin 4) (f : Test) :
    R.supercurrent (t*z) (t*y) μ α f = t • R.supercurrent z y μ α f := by
  simp only [QuantumTheory.supercurrent,Finset.smul_sum,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,smul_smul,mul_add,mul_assoc]

end ChargeLimit.Born
