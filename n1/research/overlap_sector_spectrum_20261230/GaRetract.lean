import GaClaim
import VaEnd

/-!
# An algebraic retraction compatible with fermion parity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {M : Submodule ℂ T.L}

structure Retraction (T : Theory) (M : Submodule ℂ T.L) (P : Module.End ℂ T.L) : Prop where
  range : ∀ V, P V ∈ M
  fixes : ∀ V ∈ M, P V = V
  parity : ∀ V, P (T.par V) = T.par (P V)

theorem retraction (a : Stable T M) : ∃ P, Retraction T M P := by
  obtain ⟨N,k⟩ := M.exists_isCompl
  let R := M.subtype.comp (M.linearProjOfIsCompl N k)
  have r (V) : R V ∈ M := (M.linearProjOfIsCompl N k V).2
  have f (V) (h : V ∈ M) : R V = V :=
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left k ⟨V,h⟩)
  let P := (2 : ℂ)⁻¹ • (R + T.par.comp (R.comp T.par))
  have e (V) : P V = (2 : ℂ)⁻¹ • (R V + T.par (R (T.par V))) := rfl
  refine ⟨P,fun V => M.smul_mem _ (M.add_mem (r V) (a.par _ (r _))),?_,?_⟩
  · intro V h
    rw [e,f V h,f _ (a.par _ h),par_par,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]
  · intro V
    rw [e,e,map_smul,map_add,par_par,par_par,add_comm]

def selected (T : Theory) (P : Module.End ℂ T.L) : Theory :=
  { T with field := T.field.comp P,star := T.star.comp P }

theorem selected_word (P : Module.End ℂ T.L) (l : List (T.L × Test)) :
    word (selected T P) l = word T (changeLabels T P l) := by
  rw [word,word,changeLabels,List.map_map]
  rfl

#print axioms SectorSymmetry.Retraction
#print axioms SectorSymmetry.retraction
#print axioms SectorSymmetry.selected
#print axioms SectorSymmetry.selected_word
end SectorSymmetry
