import VcSpan

/-!
# The lifted polynomial rule is independent of representatives
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}

variable {z y B C : T.H →L[ℂ] T.H}
variable {A D X Y : Module.End ℂ T.U.smooth}

def Estimate (T : Theory) (b : T.U.smooth) (r : ℝ) : Prop :=
  ∀ A ∈ localPoly T, ‖(A b : T.H)‖ ≤ r * ‖(A T.Ω : T.H)‖

theorem descend {b : T.U.smooth} {r : ℝ} (k : Estimate T b r)
    (p : A ∈ localPoly T) (q : X ∈ localPoly T) (e : A T.Ω = X T.Ω) :
    A b = X b := by
  have l := k _ ((localPoly T).sub_mem p q)
  simp only [LinearMap.sub_apply,e,sub_self,Submodule.coe_zero,norm_zero,mul_zero] at l
  exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp (le_antisymm l (norm_nonneg _))))

def onSpan {b : T.U.smooth} {r : ℝ} (k : Estimate T b r) :
    T.localVectors →ₗ[ℂ] T.H where
  toFun v := (chooseWord T v b : T.H)
  map_add' u v := by
    have e : chooseWord T (u+v) T.Ω = (chooseWord T u + chooseWord T v) T.Ω := by
      rw [choose_act,LinearMap.add_apply,choose_act,choose_act]
      rfl
    exact congrArg Subtype.val (descend k (choose_mem T _)
      ((localPoly T).add_mem (choose_mem T u) (choose_mem T v)) e)
  map_smul' c u := by
    have e : chooseWord T (c • u) T.Ω = (c • chooseWord T u) T.Ω := by
      rw [choose_act,LinearMap.smul_apply,choose_act]
      rfl
    exact congrArg Subtype.val (descend k (choose_mem T _) ((localPoly T).smul_mem c
      (choose_mem T u)) e)

#print axioms VacuumCorner.Estimate
#print axioms VacuumCorner.descend
#print axioms VacuumCorner.onSpan
end VacuumCorner
