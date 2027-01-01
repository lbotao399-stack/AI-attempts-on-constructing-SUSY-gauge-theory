import Mathlib

/-! A column block escapes the error space if there are more blocks than errors.
The error columns can be arbitrarily large and need not be independent. -/

namespace TargetFree
open Matrix
noncomputable section

variable {B I E U : Type} [Fintype B] [DecidableEq B] [Fintype I] [Fintype E]

def slab (M : Matrix U (B × I) ℂ) (b : B) : Matrix U I ℂ :=
  Matrix.of fun i j => M i (b,j)

def injectBlock (b : B) (v : I → ℂ) : B × I → ℂ :=
  fun i => if b = i.1 then v i.2 else 0

theorem inject_eval (M : Matrix U (B × I) ℂ) (b : B) (v : I → ℂ) :
    M *ᵥ injectBlock b v = slab M b *ᵥ v := by
  funext i
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,injectBlock,slab]

omit [Fintype I] in
theorem disjoint_columns (v : B → I → ℂ) (h : ∀ b, v b ≠ 0) :
    LinearIndependent ℂ (fun b => injectBlock b (v b)) := by
  rw [Fintype.linearIndependent_iff]
  intro a e b
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (h b)
  have t := congrFun e (b,j)
  simp [Finset.sum_apply,injectBlock] at t
  exact t.resolve_right hj

theorem escaping (M : Matrix U (B × I) ℂ) (C : Matrix U E ℂ)
    (h : Function.Injective M.mulVec) (hcard : Fintype.card E < Fintype.card B) :
    ∃ b : B, ∀ v w, slab M b *ᵥ v = C *ᵥ w → v = 0 := by
  by_contra! no
  choose v w e ne using no
  have hi : LinearIndependent ℂ (fun b => C *ᵥ w b) := by
    have eq : (fun b => C *ᵥ w b) =
        M.mulVecLin ∘ (fun b => injectBlock b (v b)) := by
      funext b
      exact (e b).symm.trans (inject_eval M b (v b)).symm
    rw [eq]
    exact (disjoint_columns v ne).map' _ (LinearMap.ker_eq_bot.mpr h)
  have li : LinearIndependent ℂ w := LinearIndependent.of_comp C.mulVecLin hi
  have le := li.fintype_card_le_finrank
  rw [Module.finrank_pi] at le
  exact hcard.not_ge le

theorem after_loss (M : Matrix U (B × I) ℂ) (C : Matrix U E ℂ)
    (D : Matrix E (B × I) ℂ) (h : Function.Injective (M + C * D).mulVec)
    (hcard : Fintype.card E < Fintype.card B) :
    ∃ b : B, ∀ v w, slab M b *ᵥ v = C *ᵥ w → v = 0 := by
  obtain ⟨b,hb⟩ := escaping _ C h hcard
  refine ⟨b,fun v w hv => hb v (w + D *ᵥ injectBlock b v) ?_⟩
  rw [← inject_eval,Matrix.add_mulVec,inject_eval M, hv,Matrix.mulVec_add,
    Matrix.mulVec_mulVec]

end
end TargetFree

#print axioms TargetFree.slab
#print axioms TargetFree.injectBlock
#print axioms TargetFree.inject_eval
#print axioms TargetFree.disjoint_columns
#print axioms TargetFree.escaping
#print axioms TargetFree.after_loss
