import SeaFour.Pairing
import SeaFour.Cover

/-! Three matchings recover the original four slots on every allowed path. -/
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
def wordAt (r : FixedRegulator) (U : r.gaugeConfig) (f g h k : Row r.geometry.n) (m : ℝ) :=
  (gaugeDensity r.beta U:ℂ) * fieldWord U m 4 ![f,g,h,k]

theorem signed_sum (f g h k : Row r.geometry.n) {m : ℝ} (hm : m ∈ Set.Icc (0:ℝ) 1) :
    pairing r U f g h k m - pairing r U f h g k m + pairing r U f k g h m =
      wordAt r U f g h k m := by
  rw [wordAt,← readout r U f g h k hm]
  simp only [pairing,whole,assembly,Finset.mul_sum,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]

include ht hu in
theorem all_matchings {A : ℝ} (cap : ∀ q : Panel U I J t D, invoice r U I J F H q ≤ A)
    (v : ι → ℂ) (x y : κ → ℂ)
    (a : ∑ i ∈ I, ‖v i‖^2 ≤ 1) (b : ∑ i ∈ J, ‖x i‖^2 ≤ 1)
    (c : ∑ i ∈ J, ‖y i‖^2 ≤ 1) (k : Row r.geometry.n)
    (z : ‖col (synthesis J H x)‖^2 ≤ D) (u : ‖col (synthesis J H y)‖^2 ≤ D)
    (s : ‖col k‖^2 ≤ D) :
    PathBound t (3*A) 7 (wordAt r U (synthesis I F v) (synthesis J H x)
      (synthesis J H y) k) := by
  have h₁ := one_matching r U I J F H ht hu cap v y a c _ _ z s
  have h₂ := one_matching r U I J F H ht hu cap v x a b _ _ u s
  have h₃ := one_matching r U I J F H ht hu cap v x a b _ _ s u
  rw [show 3*A = A+A+A by ring]
  apply extend_path (sum_path (signed_path h₁ h₂) h₃ le_rfl le_rfl)
  exact fun _ hm => signed_sum r U _ _ _ _ ⟨hm.1,hm.2.trans hu⟩

#print axioms XuGap.SeaFour.wordAt
#print axioms XuGap.SeaFour.signed_sum
#print axioms XuGap.SeaFour.all_matchings

end XuGap.SeaFour
