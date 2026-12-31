import OriginalActualMixedSelectedHeld432
import OriginalActualHeldCoordinateScoreBinding432
import Mathlib.Tactic
/-! Actual fixed selected held chart: Gaussian coordinate z is exactly
zeroth held substitution; every nonempty jet vanishes off J. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedSelectedHeldEnergy432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 ActualSelectedCovarianceDerived851 OriginalActualMixedSelectedHeld432
 OriginalActualHeldScorePrice432 OriginalActualHeldCoordinateScoreBinding432
variable {M:Type*}{I G R:Type}[Fintype G][DecidableEq G][Fintype R]
 [Fintype I][DecidableEq I]

omit [Fintype I] in
theorem actual_held_coordinate_same_base
    (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (J:Finset I)(g:ℝ)(a:List M→I→ℝ)(z:I→ℝ)(hg:g≠0)
    (ha:∀i∈J,a [] i=selectedMeanMixed w F O [] i+g*z i):
    selectedHeldZMixed w F O J g a z []=z:=by
  funext i
  by_cases hi:i∈J
  · simp only [selectedHeldZMixed,if_pos hi,ha i hi,add_sub_cancel_left]
    field_simp
  · simp [selectedHeldZMixed,hi]

theorem actual_mixed_held_energy_bound
    (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (J:Finset I)(g:ℝ)(a:List M→I→ℝ)(z:I→ℝ)(l u:List M)
    (A B:ℝ)(hg:0<g)(hA:0≤A)(hB:0≤B)
    (ha0:∀i∈J,a [] i=selectedMeanMixed w F O [] i+g*z i)
    (hu:u.length≤l.length)
    (ha:∀p,p≠[]→p.length≤l.length→∀i∈J,|a p i|≤A)
    (hb:∀p,p≠[]→p.length≤l.length→∀i∈J,|selectedMeanMixed w F O p i|≤B):
    energy (selectedHeldZMixed w F O J g a z u)≤
      max 1 ((J.card:ℝ)*((A+B)/g)^2)*(1+energy z):=by
  have hz:0≤energy z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  generalize hV:max 1 ((J.card:ℝ)*((A+B)/g)^2)=V
  have h1:1≤V:=hV ▸ le_max_left _ _
  have h2:(J.card:ℝ)*((A+B)/g)^2≤V:=hV ▸ le_max_right _ _
  by_cases h:u=[]
  · subst u
    rw [actual_held_coordinate_same_base w F O J g a z hg.ne' ha0]
    nlinarith [mul_nonneg (show 0≤V by linarith) hz,mul_nonneg (show 0≤V-1 by linarith) hz]
  · have he:selectedHeldZMixed w F O J g a z u=heldVelocity J g (a u) (selectedMeanMixed w F O u):=by
      funext i
      simp [selectedHeldZMixed,heldVelocity,h]
    rw [he]
    apply (held_velocity_energy hg hA hB (ha u h hu) (hb u h hu)).trans
    nlinarith [mul_nonneg (show 0≤V by linarith) hz]

end XuGap.OriginalActualMixedSelectedHeldEnergy432
#print axioms XuGap.OriginalActualMixedSelectedHeldEnergy432.actual_held_coordinate_same_base
#print axioms XuGap.OriginalActualMixedSelectedHeldEnergy432.actual_mixed_held_energy_bound
