import DmCS
import DmFactor

/-!
# Riesz representation after factoring through the vacuum orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
namespace DominatedState
variable {T : Theory}

variable {F : localPoly T →ₗ[ℂ] ℂ} {c : ℝ}

theorem column (s : Seed T) (h : Domination T F c) (hc : 0 ≤ c) (A : localPoly T) :
    ∃ u : T.H, ‖u‖ ≤ c * ‖vac T A‖ ∧ ∀ B : localPoly T,
      ⟪vac T B,u⟫_ℂ = ker s F B A := by
  obtain ⟨g,p,e⟩ := @factor (localPoly T) _ _ T.H ℂ _ _ _ _ _ (vac T)
    (dense_vac s) (row s F A) (c * ‖vac T A‖)
    (mul_nonneg hc (norm_nonneg _)) (fun X => cs s h hc A X)
  refine ⟨(InnerProductSpace.toDual ℂ T.H).symm g,?_,?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact p
  · intro B
    rw [← inner_conj_symm,InnerProductSpace.toDual_symm_apply,e]
    exact sym s h B A

theorem separate (s : Seed T) {u v : T.H}
    (k : ∀ A, ⟪vac T A,u⟫_ℂ = ⟪vac T A,v⟫_ℂ) : u = v := by
  apply ext_inner_left ℂ
  intro x
  exact (dense_vac s).induction_on (p := fun y => ⟪y,u⟫_ℂ = ⟪y,v⟫_ℂ) x
    (isClosed_eq (by fun_prop) (by fun_prop)) k

theorem matrix (s : Seed T) (h : Domination T F c) (hc : 0 ≤ c) :
    ∃ B : T.H →L[ℂ] T.H, ‖B‖ ≤ c ∧ ∀ A D : localPoly T,
      ⟪vac T D,B (vac T A)⟫_ℂ = ker s F D A := by
  choose v hv e using column s h hc
  let f : localPoly T →ₗ[ℂ] T.H := {
    toFun := v
    map_add' := by
      intro X Y
      apply separate s
      intro A
      rw [inner_add_right,e,e,e]
      exact map_add (row s F A) X Y
    map_smul' := by
      intro a X
      apply separate s
      intro A
      rw [inner_smul_right,e,e]
      exact map_smul (row s F A) a X }
  obtain ⟨B,k,d⟩ := @factor (localPoly T) _ _ T.H T.H _ _ _ _ _ (vac T)
    (dense_vac s) f c hc (fun x => hv x)
  exact ⟨B,k,fun A D => by rw [d];exact e A D⟩

#print axioms DominatedState.column
#print axioms DominatedState.separate
#print axioms DominatedState.matrix
end DominatedState
