import ThermalWords.Identification

/-! Left annihilation and the Gaussian column equation imply the missing-slot recursion. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {x : Fin N → A} {L : A →ₗ[ℂ] ℂ} {M : Kernel N}

structure Columns (M : Kernel N) (L : A →ₗ[ℂ] ℂ) (x y : Fin N → A) : Prop where
  anti : Anti x
  pair : ∀ i j, x i * y j + y j * x i = if i = j then 1 else 0
  left : ∀ j T, L (y j * T) = 0
  right : ∀ j T, L (T * y j) = L (T * compose x (M j))

variable {y : Fin N → A}


theorem Columns.kill (h : Columns M L x y) (b : Fin N) (w : List (Fin N)) (hb : ∀ i ∈ w, i ≠ b)
    (T : A) : L ((w.map x).prod * y b * T) = 0 := by
  induction w using List.reverseRecOn generalizing T with
  | nil => simpa using h.left b T
  | append_singleton l j ih =>
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,mul_assoc _ (x j)]
    have e : x j * y b = -(y b * x j) := eq_neg_of_add_eq_zero_left <|
      (h.pair j b).trans (if_neg (hb j (by simp)))
    rw [e,mul_neg,neg_mul,map_neg,← mul_assoc _ (y b),mul_assoc _ (x j),ih,neg_zero]
    exact fun i hi => hb i (by simp [hi])

theorem Columns.rule (h : Columns M L x y) : Rule M L x := by
  intro k w b hb
  have z := h.kill b (List.ofFn w) (by
    simpa only [List.mem_ofFn,Set.mem_range,forall_exists_index,forall_apply_eq_imp_iff] using hb)
    (x b)
  rw [List.map_ofFn] at z
  change L (chain x w * y b * x b) = 0 at z
  have e := h.pair b b
  rw [if_pos rfl] at e
  have p := congrArg (fun s => L (chain x w * s)) e
  simp only [mul_add,mul_one,← mul_assoc,map_add,z,add_zero] at p
  rw [← p,h.right]
  simp only [append_chain,compose,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,mul_smul_comm,
    map_sum,map_smul,smul_eq_mul,mul_assoc]

#print axioms ThermalWords.Columns
#print axioms ThermalWords.Columns.kill
#print axioms ThermalWords.Columns.rule

end ThermalWords
end
