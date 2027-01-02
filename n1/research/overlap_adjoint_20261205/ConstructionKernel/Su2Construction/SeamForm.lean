import Su2Construction.SeamCollapse

/-! Successive coordinate contractions retain the preceding seam
conditions. This works for arbitrary lattice size, with no division by n. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

variable {n : ℕ} [NeZero n]

theorem coboundary_add (η ξ : Link n → ZMod 2) :
    coboundary (η + ξ) = coboundary η + coboundary ξ := by
  funext x μ ν
  simp only [coboundary,Pi.add_apply]
  abel

theorem coboundary_neg (η : Link n → ZMod 2) : coboundary (-η) = -coboundary η := by
  funext x μ ν
  simp only [coboundary,Pi.neg_apply]
  abel

theorem coboundary_zero : coboundary (0 : Link n → ZMod 2) = 0 := by
  funext x μ ν
  simp [coboundary]

variable (B : Site n → Fin 4 → Fin 4 → ZMod 2)

def onSeams (s : Finset (Fin 4)) : Prop :=
  ∀ μ ∈ s, ∀ (x : Site n) (ν : Fin 4), (coord x μ).val + 1 < n → B x μ ν = 0

theorem seam_keep (hb : closedBackground B) {s : Finset (Fin 4)} (h : onSeams B s)
    (μ : Fin 4) : onSeams (B + coboundary (pushToSeam B μ)) (insert μ s) := by
  intro ν hν x ρ hx
  by_cases e : ν = μ
  · subst ν
    exact seam_parallel B hb x μ ρ hx
  have hn := (Finset.mem_insert.mp hν).resolve_left e
  by_cases f : ρ = μ
  · subst ρ
    have hd (y : Site n) : pushToSeam B μ (y,μ) = 0 := by simp [pushToSeam,hb.1]
    have hz (y : Site n) (hy : (coord y ν).val + 1 < n) : pushToSeam B μ (y,ν) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hb.2.1 _ μ ν,h ν hn _ μ (by rwa [transverse_coordinate _ μ ν (Ne.symm e)]),neg_zero]
    simp only [Pi.add_apply,coboundary,hd,h ν hn x μ hx,hz x hx,
      hz (advance x μ) (by rwa [advance_coord_other x μ ν (Ne.symm e)]),zero_add,sub_zero]
  rw [seam_transverse B hb x μ ν ρ e f]
  exact h ν hn _ ρ (by rwa [transverse_coordinate _ μ ν (Ne.symm e)])

theorem seam_form (hb : closedBackground B) (s : Finset (Fin 4)) :
    ∃ η : Link n → ZMod 2, onSeams (B + coboundary η) s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun μ h => (Finset.not_mem_empty μ h).elim⟩
  | @insert μ s _ ih =>
    obtain ⟨η,hη⟩ := ih
    refine ⟨η + pushToSeam (B + coboundary η) μ,?_⟩
    rw [coboundary_add,← add_assoc]
    exact seam_keep _ (shift_closed B η hb) hη μ

end XuGap.Su2Construction
end
