import SeaFour.Physical
import SeaFour.Join

/-! One majorant of the entire physical word class, including a freely chosen last row. -/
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
theorem selected_norm (v : ι → ℂ) (a : ∑ i ∈ I, ‖v i‖^2 ≤ 1) :
    ‖col (synthesis I F v)‖^2 ≤ massSq r I F := by
  rw [← dual_norm,dual_sum]
  refine (SeaIsotropy.contraction I v (fun i => SeaRows.dual (F i)) a).trans_eq ?_
  exact Finset.sum_congr rfl fun _ _ => by rw [dual_norm]

def Words (t D A : ℝ) : Prop :=
  ∀ (v : ι → ℂ) (x y : κ → ℂ), (∑ i ∈ I, ‖v i‖^2 ≤ 1) → (∑ i ∈ J, ‖x i‖^2 ≤ 1) →
    (∑ i ∈ J, ‖y i‖^2 ≤ 1) → ∀ k : Row r.geometry.n, ‖col k‖^2 ≤ D →
      PathBound t (3*A) 7 (wordAt r U (synthesis I F v) (synthesis J H x) (synthesis J H y) k)

include ht hu in
theorem words_of_cap {A : ℝ} (cap : ∀ q : Panel U I J t D, invoice r U I J F H q ≤ A)
    (e : massSq r J H ≤ D) :
    Words r U I J F H t D A := by
  intro v x y a b c k w
  exact all_matchings r U I J F H ht hu cap v x y a b c k
    ((selected_norm r J H x b).trans e) ((selected_norm r J H y c).trans e) w

theorem word_taxes {t A : ℝ} {v : ℝ → ℂ} (ht : 0 < t) (hu : t ≤ 1)
    (h : PathBound t (3*A) 7 v) (q : Walk t) :
    ‖v (q.atMass 0)‖ ≤ 3*A ∧
      SeaChiral.length v q.size q.atMass ≤ 21*A ∧
      bothLengths r v q.size q.atMass ≤ 24*A := by
  refine ⟨h.size _ ⟨q.start,(q.sorted (Nat.zero_le _)).trans q.stop⟩,?_,?_⟩
  · exact (h.walk q.size q.atMass q.sorted q.start q.stop).trans_eq (by ring)
  exact (both r h ht hu q.size q.atMass q.sorted q.start q.stop).trans_eq (by ring)

#print axioms XuGap.SeaFour.selected_norm
#print axioms XuGap.SeaFour.Words
#print axioms XuGap.SeaFour.words_of_cap
#print axioms XuGap.SeaFour.word_taxes

end XuGap.SeaFour
