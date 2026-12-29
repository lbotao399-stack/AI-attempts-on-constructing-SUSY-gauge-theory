import RegularCutoff

/-!
# Global smoothness of every locally integrable weak field on the reference cover
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}

theorem cover_smooth (hu : LocallyIntegrable u) (t : weakCover ε u) :
    ∃ v : Vec → Fiber, ContDiff ℝ ∞ v ∧ v =ᵐ[volume] u := by
  choose w a b using fun n =>
    compact_cover_smooth hu t (cover_window n).1 (cover_window n).2
  have h (n m : ℕ) :
      (fun y => coverWindow n y • w m y) = fun y => coverWindow m y • w n y := by
    apply (Continuous.ae_eq_iff_eq volume
      ((cover_window n).1.continuous.smul (a m).continuous)
      ((cover_window m).1.continuous.smul (a n).continuous)).mp
    filter_upwards [b n,b m] with x p q
    simp only [p,q]
    exact smul_comm _ _ _
  choose j k using cover_window_one
  let v := fun x => w (j x) x
  refine ⟨v,contDiff_iff_contDiffAt.mpr fun x => ?_,?_⟩
  · apply (a (j x)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [k x] with y p
    have r := congrFun (h (j x) (j y)) y
    simpa only [p,(k y).self_of_nhds,one_smul] using r
  filter_upwards [ae_all_iff.mpr b] with x q
  exact (q (j x)).trans (by rw [(k x).self_of_nhds,one_smul])

theorem cover_weak_congr (t : weakCover ε u) (q : f =ᵐ[volume] u) : weakCover ε f := by
  intro g a b
  refine (integral_congr_ae ?_).trans (t _ a b)
  filter_upwards [q] with x e
  rw [e]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cover_smooth
#print axioms XuGap.MagneticGrid.cover_weak_congr
