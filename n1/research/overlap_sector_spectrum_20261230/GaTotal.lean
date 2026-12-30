import GaClaim
import VaEnd

/-!
# Extending equalities from old compact words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {M : Submodule ℂ T.L} {γ : T.L → T.L}

theorem agree_on_words (h : Total T M) {B C : T.H →L[ℂ] T.H}
    (r : ∀ l, Allowed T M l → B (result T l) = C (result T l)) : B = C := by
  apply DFunLike.coe_injective
  refine Continuous.ext_on h B.continuous C.continuous ?_
  intro x hx
  change x ∈ Submodule.span ℂ {v | ∃ l, Allowed T M l ∧ v = result T l} at hx
  change B x = C x
  induction hx using Submodule.span_induction with
  | mem v k =>
    obtain ⟨l,c,rfl⟩ := k
    exact r l c
  | zero => rw [map_zero,map_zero]
  | add v w _ _ i j => rw [map_add,map_add,i,j]
  | smul c v _ i => rw [map_smul,map_smul,i]

theorem test_words (h : Total T M) {u v : T.H}
    (r : ∀ l, Allowed T M l → ⟪result T l,u⟫_ℂ = ⟪result T l,v⟫_ℂ) : u = v := by
  have e : (fun w : T.H => ⟪w,u⟫_ℂ) = fun w => ⟪w,v⟫_ℂ := by
    refine Continuous.ext_on h (by fun_prop) (by fun_prop) ?_
    intro x hx
    change x ∈ Submodule.span ℂ {v | ∃ l, Allowed T M l ∧ v = result T l} at hx
    change ⟪x,u⟫_ℂ = ⟪x,v⟫_ℂ
    induction hx using Submodule.span_induction with
    | mem x k =>
      obtain ⟨l,c,rfl⟩ := k
      exact r l c
    | zero => simp
    | add x y _ _ i j => rw [inner_add_left,inner_add_left,i,j]
    | smul c x _ i => rw [inner_smul_left,inner_smul_left,i]
  exact ext_inner_left ℂ (congrFun e)

theorem labels (g : Fourth T M γ) {l} (h : Allowed T M l) :
    Allowed T M (changeLabels T γ l) := by
  intro a k
  obtain ⟨y,p,rfl⟩ := List.mem_map.mp k
  exact ⟨g.label _ (h _ p).1,(h _ p).2⟩

theorem rotate_four (g : Fourth T M γ) {l} (h : Allowed T M l) :
    changeLabels T γ (changeLabels T γ (changeLabels T γ (changeLabels T γ l))) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have u := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have t := g.cycle _ (h a (List.mem_cons_self ..)).1
    change (γ (γ (γ (γ a.1))),a.2) ::
      changeLabels T γ (changeLabels T γ (changeLabels T γ (changeLabels T γ l))) = _
    rw [t,u]

theorem fourth (h : Total T M) (g : Fourth T M γ) {B : T.H →L[ℂ] T.H}
    (r : ∀ l, Allowed T M l → B (result T l) = result T (changeLabels T γ l)) (v : T.H) :
    B (B (B (B v))) = v := by
  have e : B.comp (B.comp (B.comp B)) = 1 := by
    apply agree_on_words h
    intro l c
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.one_apply]
    rw [r _ c,r _ (labels g c),r _ (labels g (labels g c)),
      r _ (labels g (labels g (labels g c))),rotate_four g c]
  exact DFunLike.congr_fun e v

#print axioms SectorSymmetry.agree_on_words
#print axioms SectorSymmetry.test_words
#print axioms SectorSymmetry.labels
#print axioms SectorSymmetry.rotate_four
#print axioms SectorSymmetry.fourth
end SectorSymmetry
