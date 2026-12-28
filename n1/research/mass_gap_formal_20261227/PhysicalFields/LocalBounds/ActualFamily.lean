import LocalBounds.ActualLocal

/-!
# Uniform C2 bounds on smoothed pairs

The quarter-unit open window accommodates both compact convolutions.
There is no projected intermediate state.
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
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {A B : Ops D} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D} {a b : Bool}

def Compose.windowLocal (m : Motion s) (A : Bool → Ops D) (p : Bool → Bool) :=
  ∀ i j : Bool, i ≠ j → ∀ t : ℝ, |t| < 1/4 → ∀ u : ℝ, |u| < 1/4 →
    translateOp m (t • basis 0) (A i) * translateOp m (u • basis 0) (A j) =
      gradePhase (p i) (p j) •
        (translateOp m (u • basis 0) (A j) * translateOp m (t • basis 0) (A i))

variable {A₀ : Bool → Ops D} {p : Bool → Bool}

def Compose.actualFamily (h : ∀ i, cutGrowth s (A₀ i) M n)
    (loc : windowLocal m A₀ p) : SeparatedFields Bool s.pieces n (M*2^n) outerTime where
  field i := Temporal.atPoint g pos (actualPoint (h i)) 0
  odd i := p i
  spectral i := Temporal.atPoint_spectral g pos (actualPoint (h i)) 0
  commute i j hij f k hf hk := actual_commute g pos (h i) (h j) 0 0 f k (p i) (p j) (by
    intro u hu v hv
    rw [zero_add,zero_add]
    exact loc i j hij u (support_single hf hu) v (support_single hk hv))

def Compose.convolvedFamily (h : ∀ i, cutGrowth s (A₀ i) M n)
    (loc : windowLocal m A₀ p) (k : ℕ) :
    SeparatedFields Bool s.pieces n (M*2^n) outerTime where
  field i := Temporal.atPoint g pos (timePoint g pos (actualPoint (h i)) _ (site_mass k)) 0
  odd i := p i
  spectral i := Temporal.atPoint_spectral g pos
    (timePoint g pos (actualPoint (h i)) _ (site_mass k)) 0
  commute i j hij f q hf hq := time_pair_commute g pos (actualPoint (h i)) _
    (actualPoint (h j)) _ (site_mass k) (site_mass k) 0 0 f q (p i) (p j)
    (fun t ht u hu => actual_commute g pos (h i) (h j) _ _ _ _ (p i) (p j) (by
      intro v hv w hw
      rw [zero_add,zero_add,← add_smul,← add_smul]
      exact loc i j hij _ (support_double hf ht k hv) _ (support_double hq hu k hw)))

theorem Compose.convolve_average (h : ∀ i, cutGrowth s (A₀ i) M n)
    (loc : windowLocal m A₀ p) (k : ℕ) (i : Bool) :
    TimeAverageOf ((convolvedFamily g pos h loc k).field i)
      ((actualFamily g pos h loc).field i) (siteTest k) := by
  have a := dyadic_average g pos (actualPoint (h i)) 0 innerTime k
  exact ⟨a.mass,a.flow,a.translate⟩

theorem Compose.convolved_bounds {K : Type*} {A : K → Bool → Ops D} {p : K → Bool → Bool}
    (hM : 0 ≤ M) (h : ∀ k i, cutGrowth s (A k i) M n)
    (loc : ∀ k, windowLocal m (A k) (p k)) :
    ∃ (d : ℕ) (C : ℝ), ∀ k, wholeBounds s (fun j =>
      siteRead g pos (actualPoint (h k false)) j 0 *
      siteRead g pos (actualPoint (h k true)) j 0) C d := by
  refine all_words (fun k => actualFamily g pos (h k) (loc k)) (by positivity)
    [false,true] (by decide) (fun _ => innerTime)
    (fun k => convolvedFamily g pos (h k) (loc k))
    (fun k => convolve_average g pos (h k) (loc k)) _ ?_
  intro k j
  simp only [SeparatedFields.smoothWord,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one]
  rfl

#print axioms XuGap.Compose.convolve_average
#print axioms XuGap.Compose.convolved_bounds
end XuGap
