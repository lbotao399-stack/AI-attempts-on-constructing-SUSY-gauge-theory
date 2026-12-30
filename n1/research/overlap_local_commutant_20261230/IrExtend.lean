import IrSingle

/-!
# Separate linearity and uniqueness of the formal adjoint
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open SpacetimeMixing
variable {B : T.H →L[ℂ] T.H}

theorem paired_poly (s : SYM T) (h : Single T B)
    {A : Module.End ℂ T.U.smooth} (p : A ∈ localPoly T) :
    ∃ D, Paired (T := T) B A D := by
  unfold localPoly at p
  induction p using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,c,rfl⟩ := ha
    exact paired_word s h l c
  | zero => exact ⟨0,by intro v w; simp,by intro v _ w _; simp⟩
  | add a b _ _ i j =>
    obtain ⟨D,e,r⟩ := i
    obtain ⟨E,f,t⟩ := j
    refine ⟨D+E,fun v w => ?_,fun v p w q => ?_⟩
    · simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_left,inner_add_right,e v w,f v w]
    · simp only [LinearMap.add_apply,Submodule.coe_add,map_add,inner_add_left,inner_add_right,
        r v p w q,t v p w q]
  | smul c a _ i =>
    obtain ⟨D,e,r⟩ := i
    refine ⟨_,e.smul c,fun v p w q => ?_⟩
    simp only [LinearMap.smul_apply,Submodule.coe_smul,map_smul,inner_smul_left,
      inner_smul_right,starRingEnd_self_apply,r v p w q]

theorem single_to_poly (s : SYM T) (h : Single T B) : Commutes T B := by
  intro A p D e
  obtain ⟨E,j,u⟩ := paired_poly s h p
  rw [IsAdj.unique (T := T) (X := A) (Y := D) (Z := E) e j]
  exact u

theorem scalar_single (s : SYM T) (c : ℂ) : Single T (c • (1 : T.H →L[ℂ] T.H)) := by
  intro V f g _ e v _ w _
  change ⟪(w : T.H),c • (T.field V f v : T.H)⟫_ℂ =
    ⟪(T.field (T.star V) g w : T.H),c • (v : T.H)⟫_ℂ
  rw [inner_smul_right,inner_smul_right,s.field_star V f g e]

#print axioms LocalCommutant.paired_poly
#print axioms LocalCommutant.single_to_poly
#print axioms LocalCommutant.scalar_single
end LocalCommutant
