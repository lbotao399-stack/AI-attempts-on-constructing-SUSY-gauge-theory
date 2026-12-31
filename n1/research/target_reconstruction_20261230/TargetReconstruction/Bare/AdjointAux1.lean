import TargetReconstruction.Bare.Nodes
namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

namespace BareAdjoint

abbrev Index := Point × Fin 4 × Fin 3
abbrev V := Index →₀ ℂ
abbrev Anti := Gluinos →ₛₗ[starRingEnd ℂ] Gluinos
abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ
abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ

def C : Spin := -(chargeConj * gamma 3)

def reflected (q : Index) : V :=
  ∑ β, C β q.2.1 • Finsupp.single (flipMatrix *ᵥ q.1, β, q.2.2) 1

/-- The opposite algebra with conjugated scalar action accounts for both
product reversal and antilinearity in the universal property. -/
lemma exists_adjoint : ∃ τ, IsAdjoint τ := by
  letI : Algebra ℂ Gluinosᵐᵒᵖ := Algebra.compHom Gluinosᵐᵒᵖ (starRingEnd ℂ)
  letI : Module ℂ Gluinosᵐᵒᵖ := Algebra.toModule
  let f : V →ₗ[ℂ] Gluinosᵐᵒᵖ :=
    Finsupp.linearCombination ℂ (fun q => MulOpposite.op (ExteriorAlgebra.ι ℂ (reflected q)))
  have range_f (v : V) : ∃ w : V, f v = MulOpposite.op (ExteriorAlgebra.ι ℂ w) := by
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      exact ⟨u + v, by rw [map_add, hu, hv, map_add, MulOpposite.op_add]⟩
    | single q z =>
      refine ⟨conj z • reflected q, ?_⟩
      unfold f
      rw [Finsupp.linearCombination_single, map_smul]
      rfl
  have sq (v : V) : f v * f v = 0 := by
    obtain ⟨w, hw⟩ := range_f v
    rw [hw, ← MulOpposite.op_mul, ExteriorAlgebra.ι_sq_zero, MulOpposite.op_zero]
  let F : Gluinos →ₐ[ℂ] Gluinosᵐᵒᵖ := ExteriorAlgebra.lift ℂ ⟨f, sq⟩
  let τ : Anti := {
    toFun := fun x => (F x).unop
    map_add' := fun x y => by rw [map_add]; rfl
    map_smul' := fun z x => by
      rw [Algebra.smul_def, map_mul, F.commutes, Algebra.smul_def, Algebra.commutes]; rfl }
  refine ⟨τ, ?_, ?_, ?_⟩
  · change (F 1).unop = 1
    rw [map_one]; rfl
  · intro a b
    change (F (a * b)).unop = _
    rw [map_mul]; rfl
  · intro z α a
    change ((ExteriorAlgebra.lift ℂ (A := Gluinosᵐᵒᵖ) (M := V) ⟨f, sq⟩) (ExteriorAlgebra.ι ℂ
      (Finsupp.single (z,α,a) 1))).unop = _
    rw [ExteriorAlgebra.lift_ι_apply]
    unfold f
    rw [Finsupp.linearCombination_single]
    change conj (1 : ℂ) • ExteriorAlgebra.ι ℂ (reflected (z,α,a)) = _
    rw [map_one, one_smul]
    simp only [reflected, map_sum, map_smul]
    rfl

lemma induction {P : Gluinos → Prop} (one : P 1)
    (gen : ∀ z α a, P (bareGluino (z,α,a)))
    (smul : ∀ (r : ℂ) x, P x → P (r • x))
    (mul : ∀ x y, P x → P y → P (x*y))
    (add : ∀ x y, P x → P y → P (x+y)) (x : Gluinos) : P x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simpa only [Algebra.smul_def, mul_one] using smul r _ one
  | mul x y hx hy => exact mul x y hx hy
  | add x y hx hy => exact add x y hx hy
  | ι v =>
    induction v using Finsupp.induction_linear with
    | zero => simpa using smul 0 _ one
    | add a b ha hb => rw [map_add]; exact add _ _ ha hb
    | single q r =>
      obtain ⟨z, α, a⟩ := q
      simpa only [bareGluino, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
        using smul r _ (gen z α a)

lemma unique {τ σ : Anti} (h : IsAdjoint τ) (k : IsAdjoint σ) (x : Gluinos) :
    τ x = σ x := by
  induction x using BareAdjoint.induction with
  | one => rw [h.one, k.one]
  | gen => rw [h.gluino, k.gluino]
  | smul r x hx => rw [map_smulₛₗ, map_smulₛₗ, hx]
  | mul x y hx hy => rw [h.mul, k.mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

lemma flip_sq : flipMatrix * flipMatrix = 1 := by
  rw [flipMatrix, diagonal_mul_diagonal]
  convert diagonal_one (n := Fin 4) (α := ℤ) using 2
  funext i
  split <;> simp

lemma turn_gen (M : Mat) (s : Spin) (z : Point) (α : Fin 4) (a : Fin 3) :
    turnGluinos M s (bareGluino (z,α,a)) =
      ∑ β, s α β • bareGluino (M *ᵥ z,β,a) := by
  simp only [turnGluinos, bareGluino, ExteriorAlgebra.map_apply_ι,
    Finsupp.linearCombination_single, one_smul, map_sum, map_smul]

lemma C_eq : C = !![0,0,0,-1; 0,0,1,0; 0,1,0,0; -1,0,0,0] := by
  have g : gamma 3 = !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0] := rfl
  ext i j
  rw [C, neg_apply, Matrix.mul_apply, Fin.sum_univ_four, g]
  fin_cases i <;> fin_cases j <;> simp [chargeConj]

lemma spin_eq (A B : SL2) : liftSpin A B =
    !![A.val 1 1,-A.val 0 1,0,0; -A.val 1 0,A.val 0 0,0,0;
       0,0,B.val 0 0,B.val 1 0; 0,0,B.val 0 1,B.val 1 1] := by
  unfold liftSpin
  rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma spin_swap {A B A' B' : SL2} (h : IsConj B A') (k : IsConj A B') (i j : Fin 4) :
    (∑ b, conj (liftSpin A B i b) * C j b) = ∑ b, C b i * liftSpin A' B' b j := by
  unfold IsConj at h k
  rw [spin_eq, spin_eq, h, k, C_eq]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four]

lemma gen_adj {τ : Anti} (h : IsAdjoint τ) (z α a) :
    τ (bareGluino (z,α,a)) = ∑ b, C b α • bareGluino (flipMatrix *ᵥ z,b,a) :=
  h.gluino z α a

lemma involutive {τ : Anti} (h : IsAdjoint τ) (x : Gluinos) : τ (τ x) = x := by
  induction x using BareAdjoint.induction with
  | one => rw [h.one, h.one]
  | gen z α a =>
    rw [gen_adj h]
    simp only [map_sum, map_smulₛₗ, gen_adj h, mulVec_mulVec, flip_sq, one_mulVec, C_eq]
    fin_cases α <;> simp [Fin.sum_univ_four]
  | smul r x hx => rw [map_smulₛₗ, map_smulₛₗ, starRingEnd_self_apply, hx]
  | mul x y hx hy => rw [h.mul, h.mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

lemma intertwine {τ : Anti} (h : IsAdjoint τ) {A B A' B' : SL2}
    (u : IsConj B A') (v : IsConj A B') (M : Mat) (x : Gluinos) :
    τ (turnGluinos M (liftSpin A B) x) =
      turnGluinos (flipMatrix * M * flipMatrix) (liftSpin A' B') (τ x) := by
  induction x using BareAdjoint.induction with
  | one => rw [map_one, h.one, map_one]
  | gen z α a =>
    simp only [turn_gen, gen_adj h, map_sum, map_smul, map_smulₛₗ,
      Finset.smul_sum, smul_smul, mulVec_mulVec, Matrix.mul_assoc, flip_sq, Matrix.mul_one]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_smul, ← Finset.sum_smul, spin_swap u v]
  | smul r x hx => rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, hx]
  | mul x y hx hy => rw [map_mul, h.mul, h.mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end BareAdjoint
end
end TargetReconstruction
