import SeaMeasured.Combined

/-! Two integrable majorants allow adaptive masses, rows and cuts without measurable maximizers. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : Ω → ι → Row r.geometry.n)
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {t D R H P K η τ a : ℝ}
variable (ht : 0 < t) (hu : t ≤ 1)
variable (hi : Integrable (effort r U I F t) μ)
    (h : (∫ z, effort r U I F t z ∂μ) ≤ H * SeaZero.volume r t)
def sizeMax (t D : ℝ) (w : Ω) : ENNReal :=
  ⨆ p : Scan I (U w) t D, ENNReal.ofReal (SeaChiral.amount r I (F w) (U w) p)

def Covers (t D : ℝ) (A B : Ω → ℝ) : Prop :=
  ∀ w, 0 ≤ A w ∧ 0 ≤ B w ∧ sizeMax r U I F t D w ≤ ENNReal.ofReal (A w) ∧
    oscillation r U I F t D w ≤ ENNReal.ofReal (B w)

include ht hu

omit [MeasurableSpace Ω] in
theorem covers (hd : 0 ≤ D) (hp : 0 < η) :
    Covers r U I F t D (constantBill r U I F t 1 D) (adjusted r U I F t 1 D η) := by
  intro w
  obtain ⟨a,b,q⟩ := dominate r U I F ht hu hd hp w
  exact ⟨a,b,iSup_le (fun p => ENNReal.ofReal_le_ofReal (q p).1),
    iSup_le (fun p => ENNReal.ofReal_le_ofReal (max_le (q p).2.1 (q p).2.2))⟩

include law hi h

theorem simultaneous (hd : 0 ≤ D) (hh : 0 ≤ H) (hp : 0 < η) (he : η ≤ 1)
    (k : 0 ≤ K) (d : D ≤ P) (b : H/2 ≤ P) (src : Budget r t (K*η^2)) :
    ∃ A B : Ω → ℝ, Integrable A μ ∧ Integrable B μ ∧
      (∫ z, A z ∂μ) / SeaZero.volume r t ≤ (D+H)/2 ∧
      (∫ z, B z ∂μ) / SeaZero.volume r 0 ≤ (2+5*K)*P*η ∧
      Covers r U I F t D A B := by
  obtain ⟨i,q⟩ := integrated r μ U I F law ht hu hi h hd hh hp he k d b src
  obtain ⟨j,a⟩ := constant_price r μ U I F law hi h D
  exact ⟨_,_,j,i,(div_le_iff₀ (normalizer r ht hu)).2
    (a.trans (le_of_eq (by ring))),q,covers r U I F ht hu hd hp⟩

#print axioms XuGap.SeaMeasured.sizeMax
#print axioms XuGap.SeaMeasured.Covers
#print axioms XuGap.SeaMeasured.covers
#print axioms XuGap.SeaMeasured.simultaneous

end XuGap.SeaMeasured
