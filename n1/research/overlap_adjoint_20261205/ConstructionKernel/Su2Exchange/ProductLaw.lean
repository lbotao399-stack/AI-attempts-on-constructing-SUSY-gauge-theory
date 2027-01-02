import Su2Exchange.Guard
import Mathlib.MeasureTheory.Integral.Pi

/-! The full product pushforward with Lebesgue measure and its exact density on every block. -/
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


theorem weighted_set {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {a : Z → ℝ}
    (hi : Integrable a μ) (ha : ∀ z, 0 ≤ a z) {A : Set Z} (hA : MeasurableSet A) :
    weighted μ a A = ENNReal.ofReal (∫ z, A.indicator a z ∂μ) := by
  rw [weighted,withDensity_apply _ hA,integral_indicator hA]
  exact (ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall ha)).symm

omit [DecidableEq I] in
theorem weight_product (a : Four → ℝ) (hi : Integrable a) (ha : ∀ x, 0 ≤ a x)
    [SigmaFinite (weighted volume a)] :
    reference I (weighted volume a) =
      weighted volume (fun x : I → Four => ∏ i, a (x i)) := by
  apply Measure.pi_eq
  intro s hs
  have hmeas : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi hs
  have hf : Integrable (fun x : I → Four => ∏ i, a (x i)) :=
    Integrable.fintype_prod (f:=fun _ : I => a) (fun _ => hi)
  have hid : (Set.univ.pi s).indicator (fun x : I → Four => ∏ i, a (x i)) =
      (fun x : I → Four => ∏ i, (s i).indicator a (x i)) := by
    funext x
    by_cases h : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      exact prod_congr rfl (fun i _ => (Set.indicator_of_mem (h i (Set.mem_univ i)) _).symm)
    rw [Set.indicator_of_not_mem h]
    simp only [Set.mem_pi,Set.mem_univ,true_implies] at h
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (Set.indicator_of_not_mem hi _)).symm
  rw [weighted_set hf (fun x => prod_nonneg fun _ _ => ha _) hmeas,hid,
    integral_fintype_prod_eq_prod I (fun i => (s i).indicator a),
    ENNReal.ofReal_prod_of_nonneg]
  · exact prod_congr rfl fun i _ => (weighted_set hi ha (hs i)).symm
  exact fun i _ => integral_nonneg (Set.indicator_nonneg (fun x _ => ha x))

omit [NeZero n] in
theorem radial_product (β : ℝ) (n : ℕ) :
    reference (Remaining n) (shellLaw β) = weighted volume (radialWeight (n:=n) β) := by
  haveI : SigmaFinite (weighted volume (shellProb β)) := inferInstanceAs (SigmaFinite (shellLaw β))
  exact weight_product _ (prob_integral β).1 (prob_nonneg β)

omit [NeZero n] in
theorem vector_haar (β : ℝ) (n : ℕ) :
    MeasurePreserving (vectorField (n:=n)) (weighted volume (radialWeight β))
      (productHaar (Remaining n)) := by
  rw [← radial_product]
  exact independent_haar β n

end XuGap.Su2Construction.Exchange
end
