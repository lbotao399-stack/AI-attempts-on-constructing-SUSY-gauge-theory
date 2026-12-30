import SeaHopping.PathOnly

/-! The common colour is arbitrary. Rotate every link once to compare the original ordered mixed readings with cyclically relabelled indices. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (i l : Fin 4) (a b : Fin 3)

theorem idle_profile (x : Site s.reference.geometry.n) (a : Fin 3) :
    readRow s (x,l,a) = SeaRoots.segment (.idle x) l a := by
  funext U j
  rcases j with ⟨y,t,b⟩
  by_cases hz : x = y
  · subst y
    by_cases hi : l = t <;> by_cases ha : a = b <;>
      simp [SeaRoots.segment,slotRow,readPath,boundary,adjoint_one,readRow,unitRow,
        Matrix.one_apply,hi,ha]
  · simp [SeaRoots.segment,readRow,slotRow,unitRow,Matrix.one_apply,hz,Ne.symm hz]

include hs in
theorem colour_coherent :
    physical s (transport p i a) (readRow s (x,l,a)) =
      physical s (transport p i 0) (readRow s (x,l,0)) := by
  rw [original hs,original hs]
  congr 1
  apply rotate_three (fun k => mixed s (transport p i k) (readRow s (x,l,k)))
  intro k
  apply SeaRoots.compare hs (cycleSites _)
  · intro U
    rw [untwist,untwist p i (k+1),Pi.smul_apply,Pi.smul_apply,pull_scale,cycle_row]
  · intro U
    rw [idle_profile,idle_profile (s:=s) l x (k+1),cycle_row]

include hs in
theorem phase_action (z : ℂ) (f w : Family s) :
    physical s (z • f) w = z * physical s f w := by
  have e := mixed_scale (s:=s) z 1 f w
  rw [one_smul,star_one,mul_one] at e
  rw [original hs,original hs,e,mul_neg]

#print axioms XuGap.SeaHopping.idle_profile
#print axioms XuGap.SeaHopping.colour_coherent
#print axioms XuGap.SeaHopping.phase_action

end XuGap.SeaHopping
