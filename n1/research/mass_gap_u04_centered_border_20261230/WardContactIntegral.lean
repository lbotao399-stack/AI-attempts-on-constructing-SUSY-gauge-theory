import XuGap.WardContactMeasure
import XuGap.WardContactBound
import XuGap.WardGramNormalize
import XuGap.WardGramIntegral

/-!
# Centered all-row estimates under the unchanged gauge law
-/

noncomputable section
open scoped BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.WardGram
open XuGap.ActualFilledCenteredNative948
namespace XuGap.WardContact

variable {n k : ℕ} [NeZero n] (β m : ℝ) (p : ℕ) {a : ℝ} (r : ℕ)

theorem integrated (e : Even n) (hm : 0 ≤ m) (hp : 0 < p) (ha : 0 < a)
    (f : Config n → Fin k → NativeRow n) (hf : Continuous f) {B : ℝ}
    (hb : ∀ U, gaugeDensity β U ≠ 0 →
      (∏ i, (Real.sqrt (|1-m| * a⁻¹) * len (f U i))) ≤ B) :
    Integrable (fun U => (gaugeDensity β U:ℂ) *
      LatticeGap.berezin U m (centered (List.ofFn (f U)))) (linkMeasure n) ∧
    ‖∫ U, (gaugeDensity β U:ℂ) *
      LatticeGap.berezin U m (centered (List.ofFn (f U))) ∂linkMeasure n‖ ≤
      comparison β m p a n * B := by
  refine ⟨centered_integrable β m f hf,?_⟩
  apply integrate_bound β m p a
    (F := fun U => LatticeGap.berezin U m (centered (List.ofFn (f U))))
  intro U hu
  exact (centered_soft β U m (f U) e hu hm ha hp).trans
    (mul_le_mul_of_nonneg_left (hb U hu) (pressure_nonneg _ _ _))

theorem normalized (e : Even n) (hm : 0 ≤ m) (hp : 0 < p)
    (ha : 0 < a) (hr : 0 < r) {C : ℝ} (hc : 0 ≤ C) (cells : ℕ)
    (h : PowerProfile β m p a r n (C*cells)) {B : ℝ} (hb : 0 ≤ B)
    (f : Config n → Fin k → NativeRow n) (hf : Continuous f)
    (hs : ∀ U, gaugeDensity β U ≠ 0 →
      (∏ i, (Real.sqrt (|1-m| * a⁻¹) * len (f U i))) ≤ B) :
    ‖LatticeGap.expect β m (fun U => centered (List.ofFn (f U)))‖ ≤
      Real.exp (r*C/2) ^ cells * B :=
  profile_cancel β m p r e hm hp ha hr hc cells h hb (integrated β m p e hm hp ha f hf hs).2

theorem physical_many (e : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1) (hp : 0 < p)
    (ha : 0 < a) (hr : 0 < r) {C : ℝ} (hc : 0 ≤ C) (cells : ℕ)
    (h : PowerProfile β m p a r n (C*cells)) {L : ℝ} (hl : 1 ≤ L)
    (k₀ : ℕ) (hk : k ≤ k₀ * cells)
    (f : Config n → Fin k → NativeRow n)
    (hf : Continuous (fun U i => smearedGluinoRow a (f U i)))
    (hs : ∀ U, gaugeDensity β U ≠ 0 → ∀ i, physicalLen a (f U i) ≤ L) :
    ‖LatticeGap.expect β m
      (fun U => centered (List.ofFn fun i => smearedGluinoRow a (f U i)))‖ ≤
      (Real.exp (r*C/2) * L ^ k₀) ^ cells := by
  have hl' : 0 ≤ L := le_trans zero_le_one hl
  rw [mul_pow,← pow_mul]
  apply normalized β m p r e hm hp ha hr hc cells h (pow_nonneg hl' _) _ hf
  intro U hu
  have hm1 : Real.sqrt |1-m| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hm')]
    exact (Real.sqrt_le_sqrt (sub_le_self _ hm)).trans_eq Real.sqrt_one
  simp only [Real.sqrt_mul (abs_nonneg _),mul_assoc,spacing ha]
  calc
    _ ≤ ∏ _i : Fin k, L := Finset.prod_le_prod
      (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (physicalLen_nn _ _))
      (fun i _ => (mul_le_of_le_one_left (physicalLen_nn _ _) hm1).trans (hs U hu i))
    _ = L ^ k := by simp
    _ ≤ _ := pow_le_pow_right₀ hl hk

#print axioms XuGap.WardContact.integrated
#print axioms XuGap.WardContact.normalized
#print axioms XuGap.WardContact.physical_many

end XuGap.WardContact
