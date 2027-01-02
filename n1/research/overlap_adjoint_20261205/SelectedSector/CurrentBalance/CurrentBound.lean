import SelectedSector.OuterScale
import SelectedSector.InnerScale

/-! Finite-period sign from one reflected square. There is no use of an infinite-volume limit of the current or of a Hamiltonian. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {P : CurrentProfile} {u C : ℝ} (W : CurrentWindow P u C)

def currentError (C : ℝ) := 225*(C^2*spatialPrice + 8*C) + 16*C^2

theorem currentError_nonneg {C : ℝ} (hc : 0 ≤ C) : 0 ≤ currentError C := by
  have := spatialPrice_nonneg
  unfold currentError
  positivity

theorem CurrentWindow.remainder (hu : 2 ≤ u) (hc : 0 ≤ C) :
    |reflectedPulse ((u^4)⁻¹) W.full + W.ward.flux| ≤ currentError C / u := by
  have hp : 0 < u := by linarith
  have e := reflectedPulse_close (f:=W.full) (g:=W.outside) (m:= -W.ward.flux)
    (h:=(u^4)⁻¹) (B:=(C^2*spatialPrice+8*C)/u) (by positivity)
    (fun t ht => by rw [sub_neg_eq_add]; exact W.inner_bound hu hc t ht)
  rw [sub_neg_eq_add,sub_add_eq_add_sub] at e
  have b := W.outer_bound hp hc
  rw [← sub_add_cancel (reflectedPulse ((u^4)⁻¹) W.full + W.ward.flux)
        (reflectedPulse ((u^4)⁻¹) W.outside)]
  exact (abs_add_le _ _).trans ((add_le_add e b).trans_eq (by unfold currentError; ring))

theorem CurrentWindow.sign (hu : 2 ≤ u) (hc : 0 ≤ C)
    (rp : 0 ≤ reflectedPulse ((u^4)⁻¹) W.full) :
    W.ward.flux ≤ currentError C / u :=
  (le_add_of_nonneg_left rp).trans ((le_abs_self _).trans (W.remainder hu hc))

#print axioms XuGap.SelectedSector.currentError
#print axioms XuGap.SelectedSector.currentError_nonneg
#print axioms XuGap.SelectedSector.CurrentWindow.remainder
#print axioms XuGap.SelectedSector.CurrentWindow.sign
end XuGap.SelectedSector
