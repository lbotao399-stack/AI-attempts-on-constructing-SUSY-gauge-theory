import IrDense
import IrClaim
import MixAdj

/-!
# A scalar vacuum action fixes the bounded operator everywhere
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open SpacetimeMixing

theorem vacuum_scalar (s : SYM T) {B : T.H →L[ℂ] T.H} (b : Commutes T B) {c : ℂ}
    (p : B T.Ω = c • (T.Ω : T.H)) : B = c • (1 : T.H →L[ℂ] T.H) := by
  have z : ∀ A ∈ localPoly T, B (A T.Ω : T.H) = c • (A T.Ω : T.H) := by
    intro A h
    obtain ⟨D,_,e⟩ := polynomial_adj s h
    apply poly_inner s
    intro Y k
    have y : Y T.Ω ∈ T.localVectors := by
      unfold localPoly at k
      induction k using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨l,d,rfl⟩ := ha
        exact Submodule.subset_span ⟨l,d,rfl⟩
      | zero => rw [LinearMap.zero_apply]; exact T.localVectors.zero_mem
      | add a b _ _ i j => rw [LinearMap.add_apply]; exact T.localVectors.add_mem i j
      | smul c a _ i => rw [LinearMap.smul_apply]; exact T.localVectors.smul_mem c i
    rw [b A h D e T.Ω (omega_mem T) _ y,p,inner_smul_right,inner_smul_right,e]
  apply ContinuousLinearMap.ext
  intro x
  have y : (fun w : T.H => B w) = fun w : T.H => c • w := by
    refine Continuous.ext_on (LocalCore.total_of_sym s) (by fun_prop) (by fun_prop) ?_
    rintro _ ⟨w,hw,rfl⟩
    change B (w : T.H) = c • (w : T.H)
    unfold Theory.localVectors at hw
    induction hw using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨l,d,rfl⟩ := ha
      exact z (word T l) (Submodule.subset_span ⟨l,d,rfl⟩)
    | zero => simp
    | add a b _ _ i j => simp only [Submodule.coe_add,map_add,smul_add,i,j]
    | smul t a _ i => simp only [Submodule.coe_smul,map_smul,i,smul_comm c t]
  exact congrFun y x

#print axioms LocalCommutant.vacuum_scalar
end LocalCommutant
