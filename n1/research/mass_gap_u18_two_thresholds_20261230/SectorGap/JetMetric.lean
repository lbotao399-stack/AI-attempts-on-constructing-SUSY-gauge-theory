import SectorGap.JetTensor
import SectorGap.JetIsometry

/-!
# The single-factor test for a symmetry of the lift

The test allows reversal of the output product. It requires
orthonormal rows for the actual one-factor action, including
orthogonality of two different letters.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Jets

theorem unit_perp {m : List Mark} {P : Raw} (a : P ∈ extent m) (d : m ≠ []) :
    pairing 1 P = 0 ∧ pairing P 1 = 0 := by
  unfold extent at a
  induction a using Submodule.span_induction with
  | mem Q u =>
    obtain ⟨l,rfl,rfl⟩ := u
    have h : l ≠ [] := by rintro rfl; exact d rfl
    rw [← word_nil,pair_words,pair_words,if_neg h.symm,if_neg h]
    exact ⟨rfl,rfl⟩
  | zero => simp
  | add P Q _ _ h k => simp only [map_add,LinearMap.add_apply,h.1,h.2,k.1,k.2,zero_add,and_self]
  | smul c P _ h =>
    rw [map_smul,map_smulₛₗ pairing,LinearMap.smul_apply,h.1,h.2,smul_zero,smul_zero]
    exact ⟨rfl,rfl⟩

variable {σ : ℂ →+* ℂ} {T : Raw →ₛₗ[σ] Raw} {r : Bool} {e : Axes}

def Rows (T : Raw →ₛₗ[σ] Raw) : Prop := ∀ p q,
  pairing (T (FreeAlgebra.ι ℂ p)) (T (FreeAlgebra.ι ℂ q)) = if p = q then 1 else 0

theorem LetterAction.isometric (h : LetterAction T r e) (b : Rows T) (l u : List Factor) :
    pairing (T (word l)) (T (word u)) = if l = u then 1 else 0 := by
  induction l generalizing u with
  | nil =>
    rw [word_nil,h.one]
    cases u with
    | nil => rw [word_nil,h.one,← word_nil,pair_words]
    | cons q u =>
      exact (unit_perp (h.word_image (q::u)) (by cases r <;> simp [sequence])).1
  | cons p l ih =>
    cases u with
    | nil =>
      rw [word_nil,h.one]
      exact (unit_perp (h.word_image (p::l)) (by cases r <;> simp [sequence])).2
    | cons q u =>
      rw [word_cons,word_cons,h.mul,h.mul,tensor r (h.atom p) (h.atom q),b,ih]
      by_cases v : p = q <;> simp [v]

theorem LetterAction.stable (h : LetterAction T r e) (b : Rows T)
    (s : ∀ z, star (σ z) = σ (star z))
    (c : ∀ P ∈ classicalZero, T P ∈ classicalZero) : Stable T := by
  refine ⟨h.level,h.slice,c,?_⟩
  intro P Q
  induction mem_word P using Submodule.span_induction with
  | mem P w =>
    obtain ⟨l,rfl⟩ := w
    induction mem_word Q using Submodule.span_induction with
    | mem Q v =>
      obtain ⟨u,rfl⟩ := v
      rw [h.isometric b,pair_words]
      split <;> simp
    | zero => simp
    | add A B _ _ a d => rw [map_add,map_add,a,d,map_add,map_add]
    | smul z A _ a => rw [map_smulₛₗ T,map_smul,a,map_smul,smul_eq_mul,smul_eq_mul,map_mul]
  | zero => simp
  | add A B _ _ a d =>
    rw [map_add,map_add pairing,LinearMap.add_apply,a,d,map_add pairing,LinearMap.add_apply,map_add]
  | smul z A _ a =>
    rw [map_smulₛₗ T,map_smulₛₗ pairing,LinearMap.smul_apply,a,map_smulₛₗ pairing,
      LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,map_mul]
    exact congrArg (fun y => y * σ (pairing A Q)) (s z)

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.unit_perp
#print axioms SectorGap.LocalOrder.Jets.LetterAction.isometric
#print axioms SectorGap.LocalOrder.Jets.LetterAction.stable
