import SeaTranslations.Sign
import SeaTranslations.Paths

/-! One stage constant works for all adjacent bare probes, with no choice of site, direction, spin, or colour after the measurement. -/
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

def amplitude (s : ActualU1ResidualStage) : ℝ :=
  -(singlet s (0,0,0,0) 0 0).re

include hs

theorem negative_real (x : Site s.reference.geometry.n) (i l : Fin 4) :
    singlet s x i l = -(amplitude s : ℂ) := by
  rw [singlet_eq hs x (0,0,0,0) i 0 l 0]
  exact Complex.ext (by simp [amplitude]) (by simp [singlet_real hs])

theorem uniform_amplitude :
    rate s.reference.geometry.n / 8 ≤ amplitude s :=
  prescribed hs _ _ _

theorem all_neighbours (x : Site s.reference.geometry.n) (i l : Fin 4) (a b : Fin 3) :
    let p := Walk.edge x i
    let f := readRow s (advance x i,otherSpin i l,b)
    let g := pairedFamily s (readRow s (x,l,a))
    let d := coefficient (s:=s) x i l
    let q := SeaEndpoint.probe (s:=s) p a b
    let u := signTag (s:=s) p a b
    best s f g (MeasurableSpace.comap Prod.snd inferInstance) = 0 ∧
    d * value s f g q = -(amplitude s : ℂ) / 3 ∧
    d * value s f g u = -(amplitude s : ℂ) / 2 ∧
    d * value s f g (positiveHalf u) = -(amplitude s : ℂ) / 4 ∧
    1/150 ≤ rate s.reference.geometry.n / 24 ∧
    rate s.reference.geometry.n / 24 ≤ ‖value s f g q‖ ∧
    best s f g (pathOnly p) = amplitude s / 2 ∧
    IsGreatest (positive_scores s f g (pathOnly p)) (amplitude s / 4) := by
  have e := signed_tests hs x i l a b
  have r := raw_table hs x i l a b
  have t : 0 ≤ amplitude s := by
    apply le_trans _ (uniform_amplitude hs)
    unfold rate
    split <;> norm_num
  dsimp only at e r ⊢
  rw [negative_real hs] at e r
  rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg t] at r
  exact ⟨r.1,e.1,e.2.1,e.2.2,constant_floor _,
    coordinate_lower hs x i l a b (prescribed hs x i l),r.2.2.2.2.2⟩

#print axioms XuGap.SeaTranslations.amplitude
#print axioms XuGap.SeaTranslations.negative_real
#print axioms XuGap.SeaTranslations.uniform_amplitude
#print axioms XuGap.SeaTranslations.all_neighbours

end XuGap.SeaTranslations
