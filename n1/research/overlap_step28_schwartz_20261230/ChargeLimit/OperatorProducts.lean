import ChargeLimit.OperatorMaximal

/-! Split positive time equally at each multiplication.
Products in this file are always products on finite words. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}

namespace Paired

lemma add (w : ShiftLaw G S) (ha : Paired G S A B) (ht : Paired G S T U) :
    Paired G S (A+T) (B+U) := by
  intro t h x y
  simp only [LinearMap.add_apply,← w.translated_apply h,map_add]
  rw [w.translated_apply,w.translated_apply,w.translated_apply,w.translated_apply,
    ha t h,ht t h]

lemma smul (w : ShiftLaw G S) (ha : Paired G S A B) (z : ℂ) :
    Paired G S (z • A) (star z • B) := by
  intro t h x y
  simp only [LinearMap.smul_apply,← w.translated_apply h,map_smulₛₗ,
    RingHom.id_apply,starRingEnd_apply,star_star]
  rw [w.translated_apply,w.translated_apply]
  exact congrArg (z • ·) (ha t h x y)

lemma mul (ha : Paired G S A B) (ht : Paired G S T U) :
    Paired G S (A*T) (U*B) := by
  intro t h x y
  rw [Module.End.mul_apply,Module.End.mul_apply,ha t h,ht t h]

end Paired

namespace Regularized
variable (w : ShiftLaw G S) (C : Carrier G)
include w C

lemma one : Regularized G S (1 : Module.End ℂ D) := by
  intro t ht
  refine ⟨1,fun x => ?_⟩
  rw [one_mul,← C.length,← C.length]
  exact w.contract C ht _ _

lemma add (ha : Regularized G S A) (hb : Regularized G S B) :
    Regularized G S (A+B) := by
  intro t ht
  obtain ⟨M,hM⟩ := ha t ht
  obtain ⟨N,hN⟩ := hb t ht
  refine ⟨M+N,fun x => ?_⟩
  rw [LinearMap.add_apply,← C.length,← w.action C ht,map_add,map_add,add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [w.action C ht,w.action C ht,C.length,C.length]
  exact add_le_add (hM x) (hN x)

lemma smul (ha : Regularized G S A) (z : ℂ) : Regularized G S (z • A) := by
  intro t ht
  obtain ⟨M,hM⟩ := ha t ht
  refine ⟨‖z‖*M,fun x => ?_⟩
  rw [LinearMap.smul_apply,← C.length,← w.action C ht,map_smul,map_smul,norm_smul,
    w.action C ht,C.length,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

lemma mul (p : Paired G S A B) (ha : Regularized G S A)
    (ht : Regularized G S T) : Regularized G S (A*T) := by
  intro t h
  have hs := half_pos h
  obtain ⟨M,hM⟩ := ha _ hs
  obtain ⟨N,hN⟩ := ht _ hs
  refine ⟨|M| * N,fun x => ?_⟩
  have he := hM (S (t/2) 0 (T x))
  rw [← C.length,← w.action C hs,p.commutes w C hs,← w.action C hs,
    ← mul_apply_eq_comp,← w.compose C hs hs,add_halves,add_zero,
    w.action C h,C.length] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul (le_abs_self M) (hN x) (Real.sqrt_nonneg _) (abs_nonneg _))

end Regularized
end ChargeLimit.Heat
