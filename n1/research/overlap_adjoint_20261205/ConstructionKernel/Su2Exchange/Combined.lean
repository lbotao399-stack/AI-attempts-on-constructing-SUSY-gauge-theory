import Su2Exchange.LocalFactors

/-! Reinsert all Pfaffian factors on the gauge chart with the same normalization for every test. -/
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

variable {G : Type} [Fintype E] [Fintype G]

omit [Fintype I] in
theorem split_row (X : E → Finset I) (Y : G → Finset I) (q : E → ℝ) (r : G → ℝ)
    (ρ : I → I → ℝ) (t : ℝ) (i : I) :
    Row (Sum.elim X Y) (Sum.elim q r) ρ t i = Row X q ρ t i + Row Y r ρ t i := by
  simp only [Row,Finset.sum_filter,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

def withPfaffian (b : E → (I → Y) → ℝ) (f : Slot (n*3) → (Remaining n → SU2) → ℝ)
    (z : Remaining n → SU2) (P : (I → Y) → Remaining n → SU2) :=
  Sum.elim b (fun e w => factor f z e (P w))

def pfChange (f : Slot (n*3) → (Remaining n → SU2) → ℝ) (z : Remaining n → SU2) :=
  ((3:ℝ)⁻¹^(6*n^4) * Real.exp (∑ i, f i z))

omit [NeZero n] in
theorem pfChange_pos (f : Slot (n*3) → (Remaining n → SU2) → ℝ) (z : Remaining n → SU2) :
    0 < pfChange f z := by unfold pfChange; positivity

omit [Fintype I] [DecidableEq I] [NeZero n] in
theorem joined_apply (b : E → (I → Y) → ℝ) (w : I → Y) :
    full (withPfaffian b f z P) w = full b w * ∏ r : Index n, factor f z r (P w) := by
  simp only [full,withPfaffian,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]

variable [MeasurableSpace Y] {γ : Measure Y} {b : E → (I → Y) → ℝ} {c : ℝ}

/-- The change of variables for the compact gauge measure alone. -/
structure GaugeChange (γ : Measure Y) (b : E → (I → Y) → ℝ)
    (P : (I → Y) → Remaining n → SU2) (β : ℝ) (V : Config n) (c : ℝ) : Prop where
  scale : 0 < c
  measurable : Measurable P
  change : ∀ a : (Remaining n → SU2) → ℂ, Continuous a →
    present γ b (fun w => a (P w)) ∧
    integralOf γ b (fun w => a (P w)) =
      (c:ℂ) * ∫ y, (gaugeDensity β (slice V y):ℂ) * a y ∂productHaar (Remaining n)

omit [DecidableEq I] in
theorem joined_integral (he : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (h : Extension β m V s f) (z : Remaining n → SU2) (hc : GaugeChange γ b P β V c)
    (a : (Remaining n → SU2) → ℂ) (ha : Continuous a) :
    present γ (withPfaffian b f z P) (fun w => a (P w)) ∧
    integralOf γ (withPfaffian b f z P) (fun w => a (P w)) =
      ((c / pfChange f z : ℝ):ℂ) * ∫ y, (sliceWeight β m V y:ℂ) * a y ∂productHaar (Remaining n) := by
  let F : (Remaining n → SU2) → ℂ := fun y => (∏ r : Index n, factor f z r y : ℝ) * a y
  have hF : Continuous F :=
    (Complex.continuous_ofReal.comp (continuous_finset_prod _ fun r _ =>
      continuous_factor h z r)).mul ha
  obtain ⟨hi,hq⟩ := hc.change F hF
  have hfun : (fun w => (full (withPfaffian b f z P) w : ℂ) * a (P w)) =
      (fun w => (full b w : ℂ) * F (P w)) := by
    funext w
    rw [joined_apply,Complex.ofReal_mul,mul_assoc]
  have hzero : (pfChange f z:ℂ) ≠ 0 := by exact_mod_cast (pfChange_pos f z).ne'
  have h2 : (fun y => (sliceWeight β m V y:ℂ) * a y) =
      (fun y => (pfChange f z:ℂ) * ((gaugeDensity β (slice V y):ℂ) * F y)) := by
    funext y
    rw [all_fields he hm hm' h z y]
    simp only [F,pfChange,Complex.ofReal_mul]
    ring
  unfold present integralOf
  rw [hfun,h2,integral_const_mul,Complex.ofReal_div,← mul_assoc,div_mul_cancel₀ _ hzero]
  exact ⟨hi,hq⟩

end XuGap.Su2Construction.Exchange
end
