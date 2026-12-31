import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Complex.Basic
namespace OriginalQuarter
noncomputable section
variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- All words from a fixed ordered spectator list by omitting any subset,
retaining the order of survivors. This is not the generated algebra of
arbitrary repeated spectator fields. -/
def orderedSubwords : List A→Set A
  | [] => {1}
  | a::xs => orderedSubwords xs ∪ (fun w=>a*w) '' orderedSubwords xs

def centerBy (p : A × ℂ) : A := p.1-p.2 • 1

def restorePair (p : A × ℂ) : A × ℂ := (centerBy p,-p.2)

theorem center_restore (p : A × ℂ) : centerBy (restorePair p)=p.1 := by
  unfold centerBy restorePair
  dsimp only
  rw [neg_smul,sub_neg_eq_add]; exact sub_add_cancel _ _

/-- Exact full-word null transfer on any fixed ordered list. The functional
F is the same linear source with the null insertion and common scalar
normalization already fixed. Every ordinary subword vanishing implies its
own-mean centered word vanishing, with no operator commutativity. -/
theorem centered_word_zero_of_subwords (F : A→ₗ[ℂ] ℂ) (xs : List (A × ℂ))
    (h : ∀w∈orderedSubwords (xs.map Prod.fst),F w=0) :
    F (xs.map centerBy).prod=0 := by
  induction xs generalizing F with
  | nil => exact h 1 (by simp [orderedSubwords])
  | cons p xs ih =>
    let FL : A→ₗ[ℂ] ℂ :=
      { toFun := fun w=>F (p.1*w)
        map_add' := by intro a b; rw [mul_add,map_add]
        map_smul' := by intro z w; rw [mul_smul_comm,map_smul]; rfl }
    have ht : ∀w∈orderedSubwords (xs.map Prod.fst),F w=0 := by
      intro w hw
      exact h w (Or.inl hw)
    have hl : ∀w∈orderedSubwords (xs.map Prod.fst),FL w=0 := by
      intro w hw
      exact h (p.1*w) (Or.inr ⟨w,hw,rfl⟩)
    have ht0 := ih F ht
    have hl0 := ih FL hl
    change F ((p.1-p.2 • 1)*(xs.map centerBy).prod)=0
    rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,ht0]
    change FL (xs.map centerBy).prod-p.2 • (0:ℂ)=0
    rw [hl0,smul_zero,sub_zero]

/-- Converse by replacing each pair (P,μ) with (A=P−μ,−μ). Vanishing beside
all centered subwords is exactly full vanishing beside ordinary subwords,
including empty word. No connected-only residual constant. -/
theorem raw_word_zero_of_centered_subwords (F : A→ₗ[ℂ] ℂ) (xs : List (A × ℂ))
    (h : ∀w∈orderedSubwords (xs.map centerBy),F w=0) :
    F (xs.map Prod.fst).prod=0 := by
  have h0 : (xs.map restorePair).map Prod.fst=xs.map centerBy := by
    rw [List.map_map]
    rfl
  have h1 : (xs.map restorePair).map centerBy=xs.map Prod.fst := by
    rw [List.map_map]
    congr 1
    funext p
    exact center_restore p
  have hc : ∀w∈orderedSubwords ((xs.map restorePair).map Prod.fst),F w=0 := by
    rw [h0]
    exact h
  have hz := centered_word_zero_of_subwords F (xs.map restorePair) hc
  rwa [h1] at hz

#print axioms centered_word_zero_of_subwords
#print axioms raw_word_zero_of_centered_subwords
end
end OriginalQuarter
