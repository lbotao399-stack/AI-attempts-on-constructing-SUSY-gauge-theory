import XuGap.KernelRows

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The first surviving degree equals the actual kernel dimension
-/

open Module
variable {N k : ℕ}

def radical (A : Kernel N) := LinearMap.ker (Matrix.vecMulLinear A)
def nullity (A : Kernel N) := finrank ℂ (radical A)

theorem combine_dot (f : Rows N k) (d : Row k) (u : Row N) :
    (d ᵥ* (f : Matrix (Fin k) (Fin N) ℂ)) ⬝ᵥ u = ∑ i, d i * (f i ⬝ᵥ u) :=
  (Matrix.dotProduct_mulVec d _ u).symm

theorem combine_kernel (A : Kernel N) (f : Rows N k)
    (h : ∀ i, f i ᵥ* A = 0) (d : Row k) :
    (d ᵥ* (f : Matrix (Fin k) (Fin N) ℂ)) ᵥ* A = 0 := by
  have e : Matrix.of f * A = 0 := by
    ext i j
    exact congrFun (h i) j
  change (d ᵥ* Matrix.of f) ᵥ* A = 0
  rw [Matrix.vecMul_vecMul,e,Matrix.vecMul_zero]

variable [NeZero N] (A : Kernel N) (f : Rows N k) (s : Skew A)
  (h : Below A k) (e : Even k) (hf : orderedWord N k A f ≠ 0)

theorem leading_pairing (hn : orderedWord N k A f ≠ 0) (d : Row k) (j : Fin k) :
    (d ᵥ* (duals A f : Matrix (Fin k) (Fin N) ℂ)) ⬝ᵥ f j = d j := by
  rw [combine_dot]
  simp [dual_pair A f hn]

include s h e hf

theorem leading_count : nullity A = k := by
  let D : Matrix (Fin k) (Fin N) ℂ := duals A f
  let E : radical A ≃ₗ[ℂ] Row k := {
    toFun := fun z j => (z : Row N) ⬝ᵥ f j
    invFun := fun d => ⟨d ᵥ* D,combine_kernel A _ (dual_kernel A f s h e) d⟩
    left_inv := by
      intro z
      apply Subtype.ext
      funext b
      let d : Row k := fun j => (z : Row N) ⬝ᵥ f j
      change (d ᵥ* D) b = (z : Row N) b
      rw [← basisRow_eval (d ᵥ* D) b,combine_dot,← basisRow_eval (z : Row N) b,kernel_expand A f s hf (z : Row N)
        z.property]
    right_inv := by
      intro d
      funext j
      exact leading_pairing A f hf d j
    map_add' := by
      intro u v
      funext i
      exact add_dotProduct _ _ _
    map_smul' := by
      intro c u
      funext i
      exact smul_dotProduct _ _ _
  }
  exact E.finrank_eq.trans ((finrank_pi ℂ).trans (Fintype.card_fin k))

omit h e hf in
theorem leading_degree (even : Even N) : Below A (nullity A) ∧
    Survives A (nullity A) ∧ Even (nullity A) ∧ nullity A ≤ N := by
  obtain ⟨k,b,t⟩ := first_exists A
  obtain ⟨le,ev⟩ := surviving_degree A even t
  obtain ⟨g,hg⟩ := t
  rw [leading_count A g s b ev hg]
  exact ⟨b,⟨g,hg⟩,ev,le⟩

#print axioms XuGap.OriginalMeasure.combine_dot
#print axioms XuGap.OriginalMeasure.combine_kernel
#print axioms XuGap.OriginalMeasure.leading_pairing
#print axioms XuGap.OriginalMeasure.leading_count
#print axioms XuGap.OriginalMeasure.leading_degree

end XuGap.OriginalMeasure
