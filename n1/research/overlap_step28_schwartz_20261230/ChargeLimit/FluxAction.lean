import ChargeLimit.FluxReading
import ChargeLimit.Leibniz

/-! Single-insertion equations suffice for the mixed relation on arbitrary
finite sums. Everything here takes place before the Gram quotient. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex
open Spectral Physical
namespace Flux

lemma bracket (A B L : EndD D) {s : ℂ} (hs : s*s = 1) :
    δ A (δ B L s) (-s) + δ B (δ A L s) (-s) = δ (A*B + B*A) L 1 := by
  simp only [δ,neg_smul,mul_sub,mul_add,sub_mul,add_mul,mul_smul_comm,
    smul_mul_assoc,smul_sub,smul_smul,neg_mul,hs,one_smul,mul_assoc]
  abel

structure Action (D : Type) [AddCommGroup D] [Module ℂ D] where
  left : Fin 2 → EndD D
  right : Fin 2 → EndD D
  lower : Fin 4 → EndD D

namespace Action
variable (q : Action D)

def anti (i j : Fin 2) := q.left i * q.right j + q.right j * q.left i

def translation (i j : Fin 2) : EndD D :=
  ∑ μ, mixedWeight i j μ • q.lower μ

def Single (L : EndD D) (s : ℂ) : Prop :=
  s*s = 1 ∧ ∀ i j,
    δ (q.left i) (δ (q.right j) L s) (-s) + δ (q.right j) (δ (q.left i) L s) (-s) =
      ∑ μ, mixedWeight i j μ • δ (q.lower μ) L 1

lemma single_iff (L : EndD D) {s : ℂ} (hs : s*s = 1) :
    q.Single L s ↔ ∀ i j, δ (q.anti i j) L 1 = δ (q.translation i j) L 1 := by
  simp only [Single,hs,true_and,bracket _ _ _ hs,anti,translation]
  simp only [δ,one_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    smul_sub,Finset.sum_sub_distrib]

/-- May be used with restricted insertion operators. One only needs
a generation proof for each tested word. -/
inductive Built : D → Prop where
  | empty (x : D) (a : ∀ i, q.left i x = 0) (b : ∀ j, q.right j x = 0)
      (p : ∀ μ, q.lower μ x = 0) : Built x
  | add {x y : D} (a : Built x) (b : Built y) : Built (x+y)
  | scale (c : ℂ) {x : D} (a : Built x) : Built (c • x)
  | insert (L : EndD D) (s : ℂ) (hl : q.Single L s) {x : D} (a : Built x) : Built (L x)

lemma Built.close {q : Action D} {x : D} (h : q.Built x) (i j : Fin 2) :
    q.anti i j x = q.translation i j x := by
  induction h with
  | empty x a b p =>
    simp [anti,translation,LinearMap.sum_apply,a,b,p]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]
  | scale _ _ ha => rw [map_smul,map_smul,ha]
  | @insert L s hl x _ ih =>
    have he := DFunLike.congr_fun (((q.single_iff L hl.1).mp hl) i j) x
    simp only [δ,one_smul,LinearMap.sub_apply,Module.End.mul_apply,ih] at he
    exact sub_left_inj.mp he

end Action
end Flux
end ChargeLimit.Heat
