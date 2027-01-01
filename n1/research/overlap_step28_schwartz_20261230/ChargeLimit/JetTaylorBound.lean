import ChargeLimit.JetStrip

/-! A two-sided third-order Taylor remainder from successive interval estimates. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ThermalJet

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open scoped ContDiff
open Chart (line first second hessian)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : ℝ × X → ℝ} {p : ℝ × X} {n : ℕ}

open LocalHaar (Env entry)
open Asymptotic (size dim)
variable {F Q : ℝ × Links E → ℝ}

variable {d q₀ : ℕ → ℝ → ℝ} {B : ℝ}

variable {g h k l : ℝ → ℝ}

lemma increment (hd : ∀ s, |s| ≤ r → HasDerivAt g (h s) s)
    (hb : ∀ s, |s| ≤ r → |h s| ≤ B) (ht : |t| ≤ r) :
    |g t - g 0| ≤ B * |t| := by
  have hr := (abs_nonneg _).trans ht
  have hu := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s (abs_le.mpr hs)).hasDerivWithinAt)
    (fun s hs => (Real.norm_eq_abs _).trans_le (hb s (abs_le.mpr hs)))
    (show (0:ℝ) ∈ Icc (-r) r from ⟨neg_nonpos.mpr hr,hr⟩) (abs_le.mp ht)
  simpa [Real.norm_eq_abs] using hu

lemma remainder (hd : ∀ s, |s| ≤ |t| → HasDerivAt g (h s) s ∧
    HasDerivAt h (k s) s ∧ HasDerivAt k (l s) s ∧ |l s| ≤ B) :
    |g t - g 0 - t*h 0 - t^2*(k 0/2)| ≤ B * |t|^3 := by
  have h1 (s) (hs : |s| ≤ |t|) : |k s - k 0| ≤ B * |t| := by
    have hb := (abs_nonneg _).trans (hd s hs).2.2.2
    exact (increment (fun s hs => (hd s hs).2.2.1) (fun s hs => (hd s hs).2.2.2) hs).trans
      (mul_le_mul_of_nonneg_left hs hb)
  have h2 (s) (hs : |s| ≤ |t|) : |h s - s*k 0 - h 0| ≤ B * |t| * |t| := by
    have hb := (abs_nonneg _).trans (h1 s hs)
    have hh (s) (hs : |s| ≤ |t|) :
        HasDerivAt (fun z => h z - z*k 0) (k s - k 0) s := by
      convert! (hd s hs).2.1.sub ((hasDerivAt_id' s).mul_const (k 0)) using 1
      ring
    simpa using (increment hh h1 hs).trans (mul_le_mul_of_nonneg_left hs hb)
  have hh (s) (hs : |s| ≤ |t|) :
      HasDerivAt (fun z => g z - z*h 0 - z^2*(k 0/2)) (h s - s*k 0 - h 0) s := by
    convert! ((hd s hs).1.sub ((hasDerivAt_id' s).mul_const (h 0))).sub
      (((hasDerivAt_id' s).pow 2).mul_const (k 0/2)) using 1
    ring
  have he := increment hh h2 (le_refl |t|)
  simp only [zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at he
  convert! he using 1
  · congr 1
    ring
  ring

end ChargeLimit.ThermalJet
