import XuGap.OriginalEnvelope
import XuGap.IntegralRadical

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Cauchy–Schwarz separately on each assignment of the spectator rows
-/

open MeasureTheory
variable {n : ℕ} {T : Type} [MeasurableSpace T] {μ : Measure T}

structure FirstPairs (μ : Measure T) (P : T → PairData n) (M : PairData n) : Prop where
  positive : ∀ x a, 0 ≤ P x a
  finite : ∀ a, Integrable (fun x => P x a) μ
  total : ∀ a, (∫ x, P x a ∂μ) = M a

variable {P Q : T → PairData n} {M N : PairData n}

theorem FirstPairs.trace (p : FirstPairs μ P M) :
    FirstPairs μ (fun x => slotTrace (P x)) (slotTrace M) := by
  constructor
  · exact fun x => slotTrace_nn (p.positive x)
  · intro a
    exact integrable_finset_sum univ fun i _ => p.finite (coordinate i :: a)
  · intro a
    simp only [slotTrace]
    rw [integral_finset_sum univ (fun i _ => p.finite (coordinate i :: a))]
    simp only [p.total]

theorem paired_integral (p : FirstPairs μ P M) (q : FirstPairs μ Q N) (l : List (Line n)) :
    Integrable (fun x => pairedRoot (P x) (Q x) l) μ ∧
    (∫ x, pairedRoot (P x) (Q x) l ∂μ) ≤ pairedRoot M N l := by
  let F : List (Line n) → List (Line n) → T → ℝ :=
    fun a b x => Real.sqrt (P x a * Q x b)
  have h : ∀ a b, Integrable (F a b) μ :=
    fun a b => geometric_integrable (fun x => p.positive x a) (fun x => q.positive x b)
      (p.finite a) (q.finite b)
  obtain ⟨u,v⟩ := integral_assign μ l F h
  refine ⟨u,v.trans_le (split_mono l ?_)⟩
  intro a b
  have t := integral_geometric (fun x => p.positive x a) (fun x => q.positive x b)
    (p.finite a) (q.finite b) (h a b)
  rw [p.total,q.total] at t
  exact t

theorem trace_integral (p : FirstPairs μ P M) (l : List (Line n)) :
    Integrable (fun x => traceRoot (P x) l) μ ∧
    (∫ x, traceRoot (P x) l ∂μ) ≤ traceRoot M l := by
  obtain ⟨u,hu⟩ := paired_integral p.trace p l
  obtain ⟨v,hv⟩ := paired_integral p p.trace l
  refine ⟨u.add v,?_⟩
  unfold traceRoot
  rw [integral_add u v]
  exact add_le_add hu hv

variable (r : XuGap.ActualU1FiniteRegulator)

theorem actual_first_pairs (S : Set r.gaugeConfig) :
    FirstPairs ((linkMeasure r.geometry.n).restrict S) (activePairs r) (pairIntegral r S) :=
  ⟨active_nonneg r,fun a => pair_integrable r a S,fun _ => rfl⟩

#print axioms XuGap.OriginalMeasure.Occupied.FirstPairs.trace
#print axioms XuGap.OriginalMeasure.Occupied.paired_integral
#print axioms XuGap.OriginalMeasure.Occupied.trace_integral
#print axioms XuGap.OriginalMeasure.Occupied.actual_first_pairs

end XuGap.OriginalMeasure.Occupied
