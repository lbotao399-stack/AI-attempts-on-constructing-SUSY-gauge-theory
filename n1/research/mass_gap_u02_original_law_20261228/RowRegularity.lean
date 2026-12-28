import XuGap.SourceRestriction

/-!
# A basis-free, all-rank criterion for a nonzero ordered source
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {I K J P : Type*} [Fintype I]

def regularOnRows (A : CBlock I) (B : Matrix K I ℂ) : Prop :=
  ∀ v, B *ᵥ v = 0 → (∀ w, B *ᵥ w = 0 → w ⬝ᵥ (A *ᵥ v) = 0) → v = 0

theorem regularOnRows_invisible {A : CBlock I} {B : Matrix K I ℂ} (h : regularOnRows A B)
    {v : I → ℂ} (ha : A *ᵥ v = 0) (hb : B *ᵥ v = 0) : v = 0 :=
  h v hb (fun w _ => by rw [ha,dotProduct_zero])

theorem dot_tests_zero (x : I → ℂ) (h : ∀ y, y ⬝ᵥ x = 0) : x = 0 := by
  classical
  funext i
  exact (single_one_dotProduct i x).symm.trans (h _)

variable [Fintype J]

theorem restrictedForm_eval (A : CBlock I) (D : Matrix I J ℂ) (x y : J → ℂ) :
    y ⬝ᵥ ((Dᵀ * A * D) *ᵥ x) = (D *ᵥ y) ⬝ᵥ (A *ᵥ (D *ᵥ x)) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

theorem regularOnRows_iff [DecidableEq J] (A : CBlock I) {B : Matrix K I ℂ}
    {D : Matrix I J ℂ} (hd : isKernelBasis B D) :
    regularOnRows A B ↔ (Dᵀ * A * D).det ≠ 0 := by
  constructor
  · intro h hz
    obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    apply hx
    apply hd.1
    rw [mulVec_zero]
    apply h _ ((hd.2 _).mpr ⟨x,rfl⟩)
    intro w hw
    obtain ⟨y,rfl⟩ := (hd.2 _).mp hw
    rw [← restrictedForm_eval,he,dotProduct_zero]
  intro h v hv hw
  obtain ⟨x,rfl⟩ := (hd.2 _).mp hv
  have hx : (Dᵀ * A * D) *ᵥ x = 0 := by
    apply dot_tests_zero
    intro y
    rw [restrictedForm_eval]
    exact hw _ ((hd.2 _).mpr ⟨y,rfl⟩)
  have he : x = 0 := by
    by_contra hz
    exact h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,hz,hx⟩)
  rw [he,mulVec_zero]

variable [Fintype K] [Fintype P] [DecidableEq I] [DecidableEq K] [DecidableEq P]

theorem sourceTop_regular_iff (e : (K ⊕ Paired P) ≃ I) (A : CBlock I)
    (ha : Aᵀ = -A) (B : Matrix K I ℂ) :
    sourceTop e A B ≠ 0 ↔ Function.Surjective B.mulVec ∧ regularOnRows A B := by
  by_cases hb : Function.Surjective B.mulVec
  · obtain ⟨D,hd⟩ := rowComplement_exists B hb e
    rw [sourceTop_restriction_iff e A ha hb hd,regularOnRows_iff A hd,and_iff_right hb]
  exact iff_of_false (fun h => hb (sourceTop_surjective e A B h)) (fun h => hb h.1)

end XuGap

#print axioms XuGap.regularOnRows_invisible
#print axioms XuGap.dot_tests_zero
#print axioms XuGap.restrictedForm_eval
#print axioms XuGap.regularOnRows_iff
#print axioms XuGap.sourceTop_regular_iff
