import Su2Exchange.Choices

/-! The thermal hypothesis uses the original real lifted Pfaffian. No extension or hybrid is tested. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}

variable [Fintype E] [MeasurableSpace Y] {γ : Measure Y} {b : E → (I → Y) → ℝ} {c : ℝ}
variable {t L g K : ℝ} {X : E → Finset I} {v : E → ℝ}
variable {D' : Free n → I → ℝ}

def liftedLaw (b : E → (I → Y) → ℝ) (P : (I → Y) → Remaining n → SU2) (m : ℝ)
    (V : Config n) (w : I → Y) :=
  full b w * ((3:ℝ)⁻¹^(6*n^4) * (Scalar.pf (Fine.lifted (slice V (P w)) m)).re)

omit [Fintype I] [MeasurableSpace Y] [DecidableEq I] in
theorem lifted_product (he : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (h : Extension β m V s f) (z : Remaining n → SU2)
    (ha : ∀ w, gaugeDensity β (slice V (P w)) = 0 → full b w = 0) :
    full (withPfaffian b f z P) = fun w => (pfChange f z)⁻¹ * liftedLaw b P m V w := by
  funext w
  rw [joined_apply,liftedLaw]
  by_cases hw : gaugeDensity β (slice V (P w)) = 0
  · rw [ha w hw,zero_mul,zero_mul,mul_zero]
  have hq := all_fields he hm hm' h z (P w)
  rw [sliceWeight,density] at hq
  rw [mul_left_cancel₀ hw hq]
  apply mul_left_cancel₀ (pfChange_pos f z).ne'
  rw [mul_inv_cancel_left₀ (pfChange_pos f z).ne']
  unfold pfChange
  ring

omit [DecidableEq I] in
theorem lifted_moment (he : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (h : Extension β m V s f) (z : Remaining n → SU2)
    (ha : ∀ w, gaugeDensity β (slice V (P w)) = 0 → full b w = 0)
    (hL : Moment (reference I γ) (liftedLaw b P m V) (fun w j => t * (u (w j))^2) L) :
    ExponentialMoment γ (withPfaffian b f z P) u t L := by
  intro K
  obtain ⟨hi,hq⟩ := hL K
  let F := fun w => Real.exp (∑ j ∈ K, t * (u (w j))^2) * liftedLaw b P m V w
  have hx := lifted_product he hm hm' h z ha
  have ht : thermal u t (withPfaffian b f z P) K = fun w => (pfChange f z)⁻¹ * F w := by
    funext w
    rw [thermal,hx,energy,mul_sum]
    unfold F
    ring
  rw [ht,hx,integral_const_mul,integral_const_mul,mul_left_comm (L^K.card)]
  exact ⟨hi.const_mul _,mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr (pfChange_pos f z).le)⟩

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem field_weights (h : Extension β m V s f) (z : Remaining n → SU2)
    (hP : Measurable P) (hw : ∀ e, Measurable (b e)) (hb : ∀ e w, 0 ≤ b e w) :
    (∀ e, Measurable (withPfaffian b f z P e)) ∧
    (∀ e w, 0 ≤ withPfaffian b f z P e w) := by
  constructor
  · rintro (e|e)
    · exact hw e
    · exact (continuous_factor h z e).measurable.comp hP
  rintro (e|e) w
  · exact hb e w
  exact (Real.exp_pos _).le

end XuGap.Su2Construction.Exchange
end
