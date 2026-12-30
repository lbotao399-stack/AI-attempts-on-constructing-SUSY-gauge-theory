import AmWords

/-!
# Adjoints stay local and apply to both sides of the test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {B : T.H →L[ℂ] T.H}

theorem paired (s : Seed T) (h : Single T B)
    {A : Module.End ℂ T.U.smooth} (p : A ∈ localPoly T) :
    ∃ D ∈ localPoly T, Paired (T := T) B A D := by
  unfold localPoly at p
  induction p using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,c,rfl⟩ := ha
    exact words s h l c
  | zero => exact ⟨0,(localPoly T).zero_mem,by intro v w; simp,by intro v _ w _; simp⟩
  | add a b _ _ i j =>
    obtain ⟨D,k,e,r⟩ := i
    obtain ⟨E,u,f,t⟩ := j
    refine ⟨D+E,(localPoly T).add_mem k u,fun v w => ?_,fun v p w q => ?_⟩
    · simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_left,inner_add_right,e v w,f v w]
    · simp only [LinearMap.add_apply,Submodule.coe_add,map_add,inner_add_left,inner_add_right,
        r v p w q,t v p w q]
  | smul c a _ i =>
    obtain ⟨D,k,e,r⟩ := i
    refine ⟨_,(localPoly T).smul_mem _ k,e.smul c,fun v p w q => ?_⟩
    simp only [LinearMap.smul_apply,Submodule.coe_smul,map_smul,inner_smul_left,
      inner_smul_right,starRingEnd_self_apply,r v p w q]

theorem as_forms (s : Seed T) (h : Single T B) : Commutes T B := by
  intro A p D e
  obtain ⟨E,_,j,u⟩ := paired s h p
  rw [IsAdj.unique (T := T) (X := A) (Y := D) (Z := E) e j]
  exact u


theorem dual (s : Seed T) {A : Module.End ℂ T.U.smooth} (p : A ∈ localPoly T) :
    ∃ D ∈ localPoly T, IsAdj A D := by
  have z : Single T 0 := by intro V f g a e v b w d; simp
  obtain ⟨D,q,h,_⟩ := paired s z p
  exact ⟨D,q,h⟩

theorem one_test (s : Seed T) (b : Commutes T B) : Single T B := by
  intro V f g k e v p w q
  exact b _ (field_poly T _ _ k) _ (s.field_star V f g e) v p w q

#print axioms MixedVacuum.paired
#print axioms MixedVacuum.as_forms
#print axioms MixedVacuum.dual
#print axioms MixedVacuum.one_test
end MixedVacuum
