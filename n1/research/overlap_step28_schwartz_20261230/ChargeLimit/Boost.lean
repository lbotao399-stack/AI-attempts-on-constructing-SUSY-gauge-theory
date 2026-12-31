import ChargeLimit.Pull
import ChargeLimit.Pauli

/-! The two spinor indices on a vacuum anticommutator transform
by left multiplication and right conjugate multiplication. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Physical.Cells
open Frames
variable {T : QuantumTheory} (V : Kinematics T)

lemma boost_pair (A : Spin) (J K : Fin 2 → Op T) (C : Pauli.M)
    (h : ∀ i j, anti V (J i) (K j) = C i j) (α β : Fin 2) :
    anti V (∑ i, (A⁻¹).val α i • pull V 0 A (J i))
        (∑ j, star ((A⁻¹).val β j) • pull V 0 A (K j)) =
      ((A⁻¹).val * C * (A⁻¹).valᴴ) α β := by
  rw [anti_linear,Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum,Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,anti_pull,h,Matrix.conjTranspose_apply,mul_comm]

lemma rest_pair (A : Spin) (J : Op T) (K : Fin 4 → Op T) (C : Fin 4 → Pauli.M)
    (α β : Fin 2) (h : ∀ μ, anti V J (K μ) = C μ α β) :
    anti V J (∑ μ, Frames.row A 3 μ • K μ) =
      (∑ μ, Frames.row A 3 μ • C μ) α β := by
  simp only [map_sum,map_smul,smul_eq_mul,h,Matrix.sum_apply,Matrix.smul_apply]

lemma shell_pair (A : Spin) (J L : Op T) (K : Fin 4 → Op T)
    (h : ∀ μ, δ J (K μ) (-1) = δ L (K μ) (-1)) :
    anti V J (∑ μ, Frames.row A 3 μ • K μ) =
      anti V L (∑ μ, Frames.row A 3 μ • K μ) := by
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro μ _
  exact congrArg (fun t : ℂ => Frames.row A 3 μ • t) (congrArg (expectation V) (h μ))

end ChargeLimit.Physical.Cells
