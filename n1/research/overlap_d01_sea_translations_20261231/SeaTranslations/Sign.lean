import SeaTranslations.Reality

/-! The common singlet is real and strictly negative. Multiply the bare readings by their known spin and seam factor to recover the same signed signal. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

open SeaEndpoint
variable (x : Site s.reference.geometry.n) (i l : Fin 4)
include hs

theorem presigned :
    (singlet s x i l).im = 0 ∧ (singlet s x i l).re ≤ -rate s.reference.geometry.n / 8 ∧
    (singlet s x i l).re < 0 := by
  have b := prescribed hs x i l
  have p : 0 < rate s.reference.geometry.n := by unfold rate; split <;> norm_num
  exact ⟨singlet_real hs _ _ _,by linarith,by linarith⟩

theorem signed_tests (a b : Fin 3) :
    let p := Walk.edge x i
    let f := readRow s (advance x i,otherSpin i l,b)
    let g := pairedFamily s (readRow s (x,l,a))
    let d := coefficient (s:=s) x i l
    d * value s f g (SeaEndpoint.probe p a b) = singlet s x i l / 3 ∧
    d * value s f g (signTag p a b) = singlet s x i l / 2 ∧
    d * value s f g (positiveHalf (signTag p a b)) = singlet s x i l / 4 := by
  dsimp only
  have h := edge_open s.reference.geometry.lower x i
  rw [entry_read hs _ _ _ _ _ h,sign_reading hs _ _ _ _ _ h,event_reading hs _ _ _ _ _ h,
    singlet_formula hs x i l a]
  simp only [← mul_div_assoc, and_self]

#print axioms XuGap.SeaTranslations.presigned
#print axioms XuGap.SeaTranslations.signed_tests

end XuGap.SeaTranslations
