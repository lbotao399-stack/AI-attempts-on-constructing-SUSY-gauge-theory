import ToVStable
import ToVField
import ChVTerm

/-! Each ordered positive-time regularization stays in the closed local space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory ChiralValues
namespace EuclideanTotal
variable {T : Theory} {B : T.U.BorelCalculus}
  {D : (E4 → ℂ) → Module.End ℂ T.U.smooth} {n : ℕ}

theorem kernels (r : LocalCore.Translations T) (b : ZeroEstimate T) (a : Realizes B D)
    (l : List (T.L × Test × (E4 → ℂ)))
    (c : ∀ y ∈ l, HasCompactSupport y.2.1 ∧ BddSymbol y.2.2) :
    (Kernels T D l T.Ω : T.H) ∈ space T := by
  induction l with
  | nil => exact vacuum T
  | cons y l ih =>
    obtain ⟨f,h⟩ := c y (List.mem_cons_self ..)
    have k := ih fun z hz => c z (List.mem_cons_of_mem _ hz)
    change (T.field y.1 y.2.1 (D y.2.2 (Kernels T D l T.Ω)) : T.H) ∈ space T
    apply field_mem r b _ _ f
    rw [a _ h]
    exact symbol_mem r B h k

theorem ordered_mem (r : LocalCore.Translations T) (b : ZeroEstimate T) (a : Realizes B D)
    (V : Fin n → T.L) (x : Fin n → E4) (h : Fin n → Test) (c : ∀ i, HasCompactSupport (h i)) :
    (ordered T D V x h T.Ω : T.H) ∈ space T := by
  rw [ordered,LinearMap.sum_apply,Submodule.coe_sum]
  apply Submodule.sum_mem
  intro o _
  rw [LinearMap.smul_apply,Submodule.coe_smul]
  apply Submodule.smul_mem
  unfold orderedTerm
  apply kernels r b a
  intro y hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  exact ⟨c _,heat_bdd (gap_nonneg x i)⟩

theorem compact {x : E4} {h : ℕ → Test} (s : ShrinksTo x h) (j : ℕ) :
    HasCompactSupport (h j) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (s j).2.2

#print axioms EuclideanTotal.kernels
#print axioms EuclideanTotal.ordered_mem
#print axioms EuclideanTotal.compact
end EuclideanTotal
