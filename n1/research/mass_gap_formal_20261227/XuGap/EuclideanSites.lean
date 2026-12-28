import XuGap.AngularDrift
import XuGap.CoordinateFrame

/-!
# Antipodal sites and the two unintegrated translation identities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (Q : Fin 4 → Module.End ℂ V) (L : SpherePair V) (t : ℝ) (v w : V)

def wickPhase (j : Fin 4) : ℂ := if j = 0 then -Complex.I else 1

def relativeSite (t : ℝ) : Momentum →L[ℝ] Momentum × Momentum :=
  (Real.exp (-t) / 2) • ((ContinuousLinearMap.id ℝ Momentum).prod
    (-(ContinuousLinearMap.id ℝ Momentum)))

theorem relativeSite_apply (x : Momentum) :
    relativeSite t x = ((Real.exp (-t)/2) • x, (Real.exp (-t)/2) • -x) := rfl

theorem relativeSite_distinct (ω : UnitSphere₃) :
    (relativeSite t ω.val).1 ≠ (relativeSite t ω.val).2 := by
  rw [relativeSite_apply]
  intro e
  have hx := smul_right_injective (M := Momentum)
    (show Real.exp (-t)/2 ≠ 0 by positivity) e
  have k : ω.val = 0 := by
    apply (smul_right_injective (M := Momentum) (by norm_num : (2:ℝ) ≠ 0))
    change (2:ℝ) • ω.val = (2:ℝ) • (0:Momentum)
    rw [smul_zero,two_smul]
    exact eq_neg_iff_add_eq_zero.mp hx
  have a := ω.property
  rw [k,norm_zero] at a
  exact zero_ne_one a

theorem relativeSite_axis (D : Momentum × Momentum →L[ℝ] ℂ) (j : Fin 4) :
    D (relativeSite t (euclidAxis j)) = (Real.exp (-t)/2:ℝ) •
      (D (euclidAxis j,0) - D (0,euclidAxis j)) := by
  change D ((Real.exp (-t)/2:ℝ) • (euclidAxis j,-euclidAxis j)) = _
  rw [map_smul,← map_sub]
  simp

#print axioms XuGap.relativeSite_apply
#print axioms XuGap.relativeSite_distinct
#print axioms XuGap.relativeSite_axis

end XuGap
