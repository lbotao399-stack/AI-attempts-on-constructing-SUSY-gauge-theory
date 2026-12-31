import SeaTrim.Exceptional

/-! The exceptional set is charged under the original energy, even at the zero endpoint. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
open SeaSquare
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι) (F : Ω → ι → Row r.geometry.n)
variable {t b D P M : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b) (hD : 0 ≤ D)
variable (cap : ∀ w, massSq r I (F w) ≤ D)
variable (σ : ι → ℝ) (T : ι → ℝ) (src : Receipts r μ U I F σ T t P)
variable (s : ℕ) (G : ∀ w, Selection r (U w) I (F w) (s+2))

variable {S : Set Ω} (mS : MeasurableSet S) (tb : t ≤ b)
variable (outside : ∀ᵐ w ∂μ, w ∉ S → ∃ Q, Cuts (U w) Q 4 ∧
    leak I (rightPart (F w) (1-Q)) (U w) b ≤ t/b*D)
variable (rare : (∫ w in S, effort r U I F t w ∂μ) ≤ (t/b)^s * M * SeaZero.volume r t)

def spend (S : Set Ω) (D t b : ℝ) (s : ℕ) (w : Ω) :=
  effort r U I F t w * (2*(D/b))^s +
    S.indicator (effort r U I F t) w * (D/t)^s

include ht hu hD tb cap outside in
theorem spend_le :
    ∀ᵐ w ∂μ, massSq r I (F w) ≤ D ∧ ∃ H R,
      Split I (F w) H R 4 (U w) ∧
      effort r U I F t w * action r I R (U w) t ^ s ≤ spend r U I F S D t b s w := by
  have pos := ht.trans_le tb
  apply outside.mono
  intro w hw
  have e := effort_nn r U I F ht hu w
  refine ⟨cap w,?_⟩
  by_cases q : w ∈ S
  · obtain ⟨H,R,x,z⟩ := uncut r (U w) I (F w) ht hu (cap w)
    refine ⟨H,R,x,?_⟩
    rw [spend,Set.indicator_of_mem q]
    apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (action_nn r (U w) I R t) z s) e
  obtain ⟨Q,u,g⟩ := hw q
  obtain ⟨H,R,x,z⟩ := covered r (U w) I (F w) ht hu (cap w) tb u g
  refine ⟨H,R,x,?_⟩
  rw [spend,Set.indicator_of_not_mem q,zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (action_nn r (U w) I R t) z s) e

def amountDue (D b P M : ℝ) (s : ℕ) := (D/b)^s * (2^s * P + M)

include ht hu hD tb cap outside src mS rare in
theorem exceptional_budget :
    TailBudget r μ U I F s t D (amountDue D b P M s) := by
  have pos := ht.trans_le tb
  obtain ⟨i,u⟩ := work_budget r μ U I F ht hu σ T src
  have f := i.mul_const ((2*(D/b))^s)
  have g := (i.indicator mS).mul_const ((D/t)^s)
  refine ⟨_,f.add g,?_,spend_le r μ U I F ht hu hD cap s tb outside⟩
  simp only [Pi.add_apply]
  rw [integral_add f g,integral_mul_const,integral_mul_const,integral_indicator mS]
  apply (add_le_add (mul_le_mul_of_nonneg_right u (by positivity))
    (mul_le_mul_of_nonneg_right rare (by positivity))).trans
  apply le_of_eq
  have v : (t/b)^s * (D/t)^s = (D/b)^s := by
    rw [← mul_pow,show t/b*(D/t) = D/b by field_simp; ring]
  rw [amountDue,mul_pow]
  linear_combination M * SeaZero.volume r t * v

#print axioms XuGap.SeaTrim.spend
#print axioms XuGap.SeaTrim.spend_le
#print axioms XuGap.SeaTrim.amountDue
#print axioms XuGap.SeaTrim.exceptional_budget

end XuGap.SeaTrim
