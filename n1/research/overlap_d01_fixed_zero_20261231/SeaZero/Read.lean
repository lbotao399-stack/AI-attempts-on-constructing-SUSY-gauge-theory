import SeaZero.Vacuum

/-! A joint Borel test reads the undivided projected atom. No cut or inverse is taken at a zero of the sea. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
variable (r : FixedRegulator) (f w : Family (bare r)) (q : Spectator (bare r))

def depth (r : FixedRegulator) := (slotCount r.geometry.n - 2)/2

def atom (m : ℝ) (U : r.gaugeConfig) (c : ℝ) : ℂ :=
  (gaugeDensity r.beta U : ℂ) * sliced U m (f U) (w U) c

def tested (m : ℝ) : r.gaugeConfig → ℂ :=
  SeaSpectator.packet (spectrumRows (n:=r.geometry.n)) (atom r f w m) q

def score (m : ℝ) : ℂ :=
  (∫ U, tested r f w q m U ∂links (bare r)) / (volume r m : ℂ)

theorem atom_deg (U : r.gaugeConfig) (c : ℝ) :
    DegreeBound (depth r) (fun m => atom r f w m U c) :=
  multiple_deg _ (slice_deg U (f U) (w U) c)

theorem test_deg (U : r.gaugeConfig) :
    DegreeBound (depth r) (fun m => tested r f w q m U) :=
  sum_deg (f := fun c m => q (U,c) * atom r f w m U c) (spectrumRows U)
    (fun c => multiple_deg _ (atom_deg r f w U c))

theorem test_stage (j : ℕ) : tested r f w q (grid j) = observed (stage r j) f w q := by
  rw [← stage_mass r j]
  rfl

theorem test_bare : tested r f w q 0 = observed (bare r) f w q := by
  rw [← bare_mass r]
  rfl

theorem score_stage (j : ℕ) :
    score r f w q (grid j) = value (stage r j) f w q := by
  rw [score, test_stage, volume_stage]
  rfl

theorem score_bare : score r f w q 0 = value (bare r) f w q := by
  rw [score,test_bare,volume_bare]
  rfl

#print axioms XuGap.SeaZero.depth
#print axioms XuGap.SeaZero.atom
#print axioms XuGap.SeaZero.tested
#print axioms XuGap.SeaZero.score
#print axioms XuGap.SeaZero.atom_deg
#print axioms XuGap.SeaZero.test_deg
#print axioms XuGap.SeaZero.test_stage
#print axioms XuGap.SeaZero.test_bare
#print axioms XuGap.SeaZero.score_stage
#print axioms XuGap.SeaZero.score_bare

end XuGap.SeaZero
