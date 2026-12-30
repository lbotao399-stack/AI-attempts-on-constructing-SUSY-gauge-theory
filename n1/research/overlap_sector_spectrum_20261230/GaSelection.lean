import GaRetract
import GaCommutant

/-!
# Selected fields and their local test domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {M : Submodule ℂ T.L} {P : Module.End ℂ T.L}

theorem projected (p : Retraction T M P) {l : List (T.L × Test)}
    (k : CompactWord (T := T) l) : Allowed T M (changeLabels T P l) := by
  intro v h
  obtain ⟨u,a,rfl⟩ := List.mem_map.mp h
  exact ⟨p.range _,k u a⟩

theorem unchanged (p : Retraction T M P) {l : List (T.L × Test)} (k : Allowed T M l) :
    changeLabels T P l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have u := ih (fun v h => k v (List.mem_cons_of_mem _ h))
    have t := p.fixes a.1 (k a (List.mem_cons_self ..)).1
    change (P a.1,a.2) :: changeLabels T P l = _
    rw [t,u]

theorem selected_space (p : Retraction T M P) : (selected T P).localVectors = old T M := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨l,c,rfl⟩
    refine Submodule.subset_span ⟨changeLabels T P l,projected p c,?_⟩
    exact DFunLike.congr_fun (selected_word (T := T) P l) T.Ω
  · apply Submodule.span_le.mpr
    rintro v ⟨l,k,rfl⟩
    refine Submodule.subset_span ⟨l,fun a h => (k a h).2,?_⟩
    have e := selected_word (T := T) P l
    rw [unchanged p k] at e
    exact DFunLike.congr_fun e.symm T.Ω

theorem selected_poly (p : Retraction T M P) : localPoly (selected T P) ≤ localPoly T := by
  apply Submodule.span_le.mpr
  rintro v ⟨l,k,rfl⟩
  exact Submodule.subset_span ⟨_,fun a h => (projected p k a h).2,selected_word P l⟩

theorem total_old (h : Total T M) : LocalCore.Total T.U (old T M) := by
  apply Dense.mono _ h
  intro x hx
  change x ∈ Submodule.span ℂ {v | ∃ l, Allowed T M l ∧ v = result T l} at hx
  induction hx using Submodule.span_induction with
  | mem v k =>
    obtain ⟨l,c,rfl⟩ := k
    exact ⟨word T l T.Ω,Submodule.subset_span ⟨l,c,rfl⟩,rfl⟩
  | zero => exact ⟨0,(old T M).zero_mem,rfl⟩
  | add v w _ _ i j =>
    obtain ⟨u,b,rfl⟩ := i
    obtain ⟨x,c,rfl⟩ := j
    exact ⟨_,(old T M).add_mem b c,rfl⟩
  | smul t v _ i =>
    obtain ⟨u,b,rfl⟩ := i
    exact ⟨_,(old T M).smul_mem t b,rfl⟩

#print axioms SectorSymmetry.projected
#print axioms SectorSymmetry.unchanged
#print axioms SectorSymmetry.selected_space
#print axioms SectorSymmetry.selected_poly
#print axioms SectorSymmetry.total_old
end SectorSymmetry
