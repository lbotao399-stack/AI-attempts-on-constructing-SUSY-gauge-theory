import MixLocal
import CoreDense
import GoT.Lib.Labels

/-!
# Extensionality using only compact vacuum words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open SpacetimeMixing

theorem omega_mem (T : Theory) : T.Ω ∈ T.localVectors :=
  Submodule.subset_span ⟨[],by intro p hp; simp at hp,rfl⟩

theorem poly_inner (s : SYM T) {u v : T.H}
    (h : ∀ A ∈ localPoly T, ⟪(A T.Ω : T.H),u⟫_ℂ = ⟪(A T.Ω : T.H),v⟫_ℂ) :
    u = v := by
  have z := LocalCore.total_of_sym s
  have e : (fun w : T.H => ⟪w,u⟫_ℂ) = fun w : T.H => ⟪w,v⟫_ℂ := by
    refine Continuous.ext_on z (by fun_prop) (by fun_prop) ?_
    rintro _ ⟨w,hw,rfl⟩
    change ⟪(w : T.H),u⟫_ℂ = ⟪(w : T.H),v⟫_ℂ
    unfold Theory.localVectors at hw
    induction hw using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨l,c,rfl⟩ := ha
      exact h (word T l) (Submodule.subset_span ⟨l,c,rfl⟩)
    | zero => simp
    | add a b _ _ i j => simp only [Submodule.coe_add,inner_add_left,i,j]
    | smul c a _ i => simp only [Submodule.coe_smul,inner_smul_left,i]
  exact ext_inner_left ℂ (congrFun e)

#print axioms LocalCommutant.omega_mem
#print axioms LocalCommutant.poly_inner
end LocalCommutant
