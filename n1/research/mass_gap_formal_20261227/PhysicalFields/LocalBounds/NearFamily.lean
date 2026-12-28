import LocalBounds.ActualProduct
import LocalBounds.InwardFamily

/-!
# Products of actual operators with a short spacelike window

The outer time smearing has radius 2⁻ᵏ/8. The inner smearing is the
original test with index k+j. The identification at time zero therefore
uses a tail of the same sequence.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {A B : Ops D} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D} {a b : Bool}

variable {P : Point s} {f : TimeTest} {ξ η : ℝ → Spacetime} {i : ℕ}

variable {A' B' : Ops D}

theorem Compose.near_single (k : ℕ) {p : TimeTest}
    (hp : ∀ t, (smallTime outerTime k).rOut ≤ |t| → p t = 0)
    {t : ℝ} (ht : p t ≠ 0) : |t| < rayFloor k/4 := by
  have h : |t| < (1/8) / (2:ℝ)^k := lt_of_not_ge (fun e => ht (hp t e))
  rw [div_eq_mul_inv _ ((2:ℝ)^k)] at h
  unfold rayFloor
  linarith [show 0 < ((2:ℝ)^k)⁻¹ by positivity]

theorem Compose.near_double (k : ℕ) {p : TimeTest}
    (hp : ∀ t, (smallTime outerTime k).rOut ≤ |t| → p t = 0)
    {t u : ℝ} (ht : p t ≠ 0) (j : ℕ) (hu : siteTest (k+j) u ≠ 0) :
    |t+u| < rayFloor k/4 := by
  have h : |t| < (1/8) / (2:ℝ)^k := lt_of_not_ge (fun e => ht (hp t e))
  rw [← small_shift] at hu
  have hs := timeBump_support (smallTime innerTime k) j
    (show u ∈ Function.support ⇑(timeDilate (timeBump (smallTime innerTime k)) (2^j)) from hu)
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hs
  have hi : |u| ≤ (1/16) / (2:ℝ)^k :=
    hs.trans (div_le_self (smallTime innerTime k).rOut_pos.le (one_le_pow₀ (by norm_num)))
  rw [div_eq_mul_inv _ ((2:ℝ)^k)] at h hi
  unfold rayFloor
  linarith [abs_add_le t u,show 0 < ((2:ℝ)^k)⁻¹ by positivity]

variable {k₀ : ℕ}

def Compose.nearLocal (k₀ : ℕ) (m : Motion s) (A : Bool → Ops D) (p : Bool → Bool) :=
  ∀ i j : Bool, i ≠ j → ∀ t : ℝ, |t| < rayFloor k₀/4 → ∀ u : ℝ, |u| < rayFloor k₀/4 →
    translateOp m (t • basis 0) (A i) * translateOp m (u • basis 0) (A j) =
      gradePhase (p i) (p j) •
        (translateOp m (u • basis 0) (A j) * translateOp m (t • basis 0) (A i))

variable {A₀ : Bool → Ops D} {p : Bool → Bool}

def Compose.nearFamily (h : ∀ i, cutGrowth s (A₀ i) M n)
    (loc : nearLocal k₀ m A₀ p) : SeparatedFields Bool s.pieces n (M*2^n) (smallTime outerTime k₀) where
  field i := Temporal.atPoint g pos (actualPoint (h i)) 0
  odd i := p i
  spectral i := Temporal.atPoint_spectral g pos (actualPoint (h i)) 0
  commute i j hij f k hf hk := actual_commute g pos (h i) (h j) 0 0 f k (p i) (p j) (by
    intro u hu v hv
    rw [zero_add,zero_add]
    exact loc i j hij u (near_single k₀ hf hu) v (near_single k₀ hk hv))

def Compose.nearAverage (h : ∀ i, cutGrowth s (A₀ i) M n)
    (loc : nearLocal k₀ m A₀ p) (k : ℕ) :
    SeparatedFields Bool s.pieces n (M*2^n) (smallTime outerTime k₀) where
  field i := Temporal.atPoint g pos (timePoint g pos (actualPoint (h i)) _ (site_mass (k₀+k))) 0
  odd i := p i
  spectral i := Temporal.atPoint_spectral g pos
    (timePoint g pos (actualPoint (h i)) _ (site_mass (k₀+k))) 0
  commute i j hij f q hf hq := time_pair_commute g pos (actualPoint (h i)) _
    (actualPoint (h j)) _ (site_mass (k₀+k)) (site_mass (k₀+k)) 0 0 f q (p i) (p j)
    (fun t ht u hu => actual_commute g pos (h i) (h j) _ _ _ _ (p i) (p j) (by
      intro v hv w hw
      rw [zero_add,zero_add,← add_smul,← add_smul]
      exact loc i j hij _ (near_double k₀ hf ht k hv) _ (near_double k₀ hq hu k hw)))

theorem Compose.near_average (h : ∀ i, cutGrowth s (A₀ i) M n)
    (loc : nearLocal k₀ m A₀ p) (k : ℕ) (i : Bool) :
    TimeAverageOf ((nearAverage g pos h loc k).field i)
      ((nearFamily g pos h loc).field i) (timeDilate (timeBump (smallTime innerTime k₀)) (2^k)) := by
  rw [small_shift]
  have a := dyadic_average g pos (actualPoint (h i)) 0 innerTime (k₀+k)
  exact ⟨a.mass,a.flow,a.translate⟩

theorem Compose.near_bounds {K : Type*} {A : K → Bool → Ops D} {p : K → Bool → Bool}
    (hM : 0 ≤ M) (h : ∀ k i, cutGrowth s (A k i) M n)
    (loc : ∀ k, nearLocal k₀ m (A k) (p k)) :
    ∃ (d : ℕ) (C : ℝ), ∀ k, wholeBounds s (fun j =>
      siteRead g pos (actualPoint (h k false)) (k₀+j) 0 *
      siteRead g pos (actualPoint (h k true)) (k₀+j) 0) C d := by
  refine all_words (fun k => nearFamily g pos (h k) (loc k)) (by positivity)
    [false,true] (by decide) (fun _ => smallTime innerTime k₀)
    (fun k => nearAverage g pos (h k) (loc k))
    (fun k => near_average g pos (h k) (loc k)) _ ?_
  intro k j
  simp only [SeparatedFields.smoothWord,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,small_shift]
  rfl

#print axioms XuGap.Compose.near_single
#print axioms XuGap.Compose.near_double
#print axioms XuGap.Compose.near_average
#print axioms XuGap.Compose.near_bounds
end XuGap
