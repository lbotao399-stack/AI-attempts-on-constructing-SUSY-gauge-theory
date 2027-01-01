import SeaFour.Series
import SeaFour.Plain

/-! Total variation of one matched sum after charging every height pair separately. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaMeasured
variable (r : FixedRegulator) (U : r.gaugeConfig) {ι κ : Type*} (I : Finset ι) (J : Finset κ)
variable (F : ι → Row r.geometry.n) (H : κ → Row r.geometry.n)
variable {t D R : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hD : 0 ≤ D) (hR : 0 < R)
variable (p : Panel U I J t D)
def pairing (r : FixedRegulator) (U : r.gaugeConfig) (f g h k : Row r.geometry.n) (m : ℝ) :=
  ∑ c ∈ spectrumRows U, ∑ d ∈ spectrumRows U,
    (gaugeDensity r.beta U:ℂ) * block U f g h k c d m

include ht hu in
theorem panel_sum :
    PathBound t (invoice r U I J F H p) 7
      (fun m => ∑ c ∈ spectrumRows U, ∑ d ∈ spectrumRows U, entry r U I J F H p c d m) := by
  unfold invoice
  refine series _ (fun c m => ∑ d ∈ spectrumRows U, entry r U I J F H p c d m)
    _ (by norm_num) ?_
  intro c hc
  exact series _ (entry r U I J F H p c) _ (by norm_num)
    (fun _ hd => entry_path r U I J F H ht hu p hc hd)

include ht hu in
theorem one_matching {A : ℝ}
    (cap : ∀ q : Panel U I J t D, invoice r U I J F H q ≤ A)
    (v : ι → ℂ) (w : κ → ℂ)
    (a : ∑ i ∈ I, ‖v i‖^2 ≤ 1) (b : ∑ i ∈ J, ‖w i‖^2 ≤ 1)
    (g k : Row r.geometry.n) (l : ‖col g‖^2 ≤ D) (s : ‖col k‖^2 ≤ D) :
    PathBound t A 7 (pairing r U (synthesis I F v) g (synthesis J H w) k) := by
  let q := standard U g k I J v w a b l s ht
  have h := panel_sum r U I J F H ht hu q
  refine ⟨h.nn.trans (cap q),h.cost,fun m z => (h.size m z).trans (cap q),?_⟩
  intro n x u y e
  exact (h.walk n x u y e).trans (mul_le_mul_of_nonneg_left (cap q) h.cost)

#print axioms XuGap.SeaFour.pairing
#print axioms XuGap.SeaFour.panel_sum
#print axioms XuGap.SeaFour.one_matching

end XuGap.SeaFour
