import XuGap.Sprint09NativePuncture

/-!
Two orbit bounds and two physical boundary conventions in a single source
estimate. Minima are taken before the original gauge integral.
-/
namespace XuGap.Sprint09
noncomputable section
open Finset MeasureTheory ActualFiniteSU2OverlapU01
open scoped Classical ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If a shift crosses out of support, pay its actual mass directly.
In particular there is no spectral comparison with an inadmissible draw. -/
def displacement (J : Finset ι) (a b : ℝ) (x y : Spectrum ι) : ℝ :=
  if a = 0 ∨ b = 0 then selected J a x
  else 2 * selected J b y + budget J a b x y

theorem displacement_bound (J : Finset ι) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x y : Spectrum ι) : selected J a x ≤ displacement J a b x y := by
  unfold displacement
  split
  · exact le_rfl
  · exact selected_transport J ha hb x y

def pathBound (m : ℕ) (X : ℕ → Spectrum ι) (w : ℕ → ℝ) (J : ℕ → Finset ι) : ℝ :=
  min (orbitBound m X w J)
    (∑ k ∈ range (m+1), displacement (J k) (w k) (w 0) (X k) (X 0))

theorem pathBound_lead (m : ℕ) (X : ℕ → Spectrum ι) (w : ℕ → ℝ) (J : ℕ → Finset ι)
    (hw : ∀ k, 0 ≤ w k) :
    (∑ k ∈ range (m+1), selected (J k) (w k) (X k)) ≤ pathBound m X w J :=
  le_min (visit_bound m X w J) (sum_le_sum fun k _ =>
    displacement_bound (J k) (hw k) (hw 0) (X k) (X 0))

theorem accumulate (m : ℕ) (X : ℕ → Spectrum ι) (w : ℕ → ℝ) (J : ℕ → Finset ι)
    (hw : ∀ k, 0 ≤ w k) (c : ℝ) (hc : 0 ≤ c) (f : ℕ → ℝ≥0∞)
    (hf : ∀ k, f k ≤ ENNReal.ofReal (c * selected (J k) (w k) (X k))) :
    (∑ k ∈ range (m+1), f k) ≤ ENNReal.ofReal (c * pathBound m X w J) := by
  refine (sum_le_sum fun k _ => hf k).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hc (selected_nonneg _ _ _)),
    ← mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pathBound_lead m X w J hw) hc)

variable {n : ℕ} [NeZero n]

def allBound (m : ℕ) (p : ℕ → Config n) (a δ κ β q : ℝ) (G : Finset ℝ)
    (U : Config n) : ℝ≥0∞ :=
  let X := fun k => fineSpectrum (p k * U)
  let w := fun k => q * rootDensity β (p k * U)
  min (ENNReal.ofReal (32 * pathBound m X w (fun k => boundary (X k) a δ κ G)))
    (ENNReal.ofReal (160 * pathBound m X w (fun k => fringe (X k) (grid a δ G) κ)))

theorem allBound_sum (m : ℕ) (p : ℕ → Config n) (a δ β : ℝ) {κ q : ℝ}
    (hk : 0 ≤ κ) (hk' : κ ≤ 1/3) (hq : 0 < q) (G : Finset ℝ) (U : Config n) :
    (∑ k ∈ range (m+1), worstNear a δ κ β q G (p k * U)) ≤
      allBound m p a δ κ β q G U := by
  let X := fun k => fineSpectrum (p k * U)
  let w := fun k => q * rootDensity β (p k * U)
  have hw : ∀ k, 0 ≤ w k := fun _ => mul_nonneg hq.le (root_nonneg _ _)
  apply le_min
  · refine accumulate m X w (fun k => boundary (X k) a δ κ G) hw 32 (by norm_num) _ ?_
    intro k
    exact (worst_bound a δ β hk hk' hq G (p k * U)).trans
      (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · refine accumulate m X w (fun k => fringe (X k) (grid a δ G) κ) hw 160 (by norm_num) _ ?_
    intro k
    exact (worst_bound a δ β hk hk' hq G (p k * U)).trans
      (ENNReal.ofReal_le_ofReal (min_le_right _ _))

/-- The same massless denominator as U01. Its positivity on the original
trajectory is required for the physical interpretation as a normalization. -/
def masslessZ (n : ℕ) [NeZero n] (β : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (denominator (n:=n) β masslessTuning).re

theorem every_cutoff (m : ℕ) (p : ℕ → Config n) (a δ β K : ℝ) {κ q : ℝ}
    (hk : 0 ≤ κ) (hk' : κ ≤ 1/3) (hq : 0 < q) (G : Finset ℝ) :
    ENNReal.ofReal (K^2) * (((m+1 : ℕ) : ℝ≥0∞) *
      ∫⁻ U, worstNear a δ κ β q G U ∂linkMeasure n) / masslessZ n β ≤
    ENNReal.ofReal (K^2) * (∫⁻ U, allBound m p a δ κ β q G U ∂linkMeasure n) /
      masslessZ n β := by
  letI : Measure.IsMulLeftInvariant (linkMeasure n) := by unfold linkMeasure; infer_instance
  refine ENNReal.div_le_div_right (mul_le_mul_left' ?_ _) _
  exact (haar_sum (linkMeasure n) (m+1) p (worstNear a δ κ β q G)).trans
    (lintegral_mono (allBound_sum m p a δ β hk hk' hq G))

end
end XuGap.Sprint09

#print axioms XuGap.Sprint09.displacement_bound
#print axioms XuGap.Sprint09.pathBound_lead
#print axioms XuGap.Sprint09.accumulate
#print axioms XuGap.Sprint09.allBound_sum
#print axioms XuGap.Sprint09.every_cutoff
