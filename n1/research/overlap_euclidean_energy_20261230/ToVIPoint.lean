import ToVIGram
import ToVIWeak
import ToVIHeat

/-! Construct the point vector using only the OS kernel, then identify all
its weak matrix elements with the regularized ordered heat word. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Theory ChiralValues
namespace OSInsertion
variable {W : Type} {T : Theory} {n : ℕ} {B : T.U.BorelCalculus}
  {P : ℝ → T.H →L[ℂ] T.H} {D : (E4 → ℂ) → Module.End ℂ T.U.smooth}

theorem point {A : W → T.H} {K : W → W → ℂ}
    (gram : ∀ a b, ⟪A a,A b⟫_ℂ = K a b) (d : Dense (Submodule.span ℂ (range A) : Set T.H))
    (m : Matches B P) (j : Realizes B D) {V : Fin (n+1) → T.L} {x : Fin (n+1) → E4}
    {u : ℕ → W} (tests : PointData T P A K V x u) :
    ∃ y, Tendsto (fun k => A (u k)) atTop (𝓝 y) ∧
      EuclideanTotal.Positive x ∧ EuclideanTotal.AtPoints B D V x y := by
  obtain ⟨p,⟨z,l⟩,h,shrinks,t⟩ := tests
  have l' : Tendsto (fun k : ℕ × ℕ => ⟪A (u k.1),A (u k.2)⟫_ℂ) atTop (𝓝 z) := by
    simpa only [gram] using l
  obtain ⟨y,a⟩ := norm_limit (fun k => A (u k)) z l'
  refine ⟨y,a,p,fun w => ⟨h,shrinks,?_⟩⟩
  let X := fun k => insertions T P (fun t => D (heat t)) V x (fun i => h i k)
  obtain ⟨⟨C,c⟩,q⟩ := t _ (heat_lift m j)
  obtain ⟨L,r⟩ := a.norm.bddAbove_range
  have b : ∃ M : ℝ, ∀ k, ‖X k - A (u k)‖ ≤ M :=
    ⟨C+L,fun k => (norm_sub_le _ _).trans (add_le_add (c k) (r (Set.mem_range_self k)))⟩
  have f : ∀ i, Tendsto (fun k => ⟪A i,X k - A (u k)⟫_ℂ) atTop (𝓝 0) := by
    intro i
    simpa only [inner_sub_right,gram] using q i
  have e := (weak_dense A d b f w).add (tendsto_const_nhds (x := w) |>.inner (𝕜 := ℂ) a)
  simpa only [inner_sub_right,sub_add_cancel,zero_add,X,inserted m D V p] using e

#print axioms OSInsertion.point
end OSInsertion
