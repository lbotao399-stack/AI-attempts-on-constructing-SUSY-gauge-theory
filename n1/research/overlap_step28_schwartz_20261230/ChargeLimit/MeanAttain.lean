import ChargeLimit.AverageShift
import ChargeLimit.ShortMean
import ChargeLimit.MeanTests

/-! Exact matching from arbitrarily accurate finite measurements on
the *unseparated* average. One fit works across all sectors. No
boundedness hypothesis on the approximate fits. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Physical.TestFamily
open Moment

variable (B : TestFamily) {S : Type} [MeasurableSpace S] {P : Measure S}
    {T : S → QuantumTheory} {M : Functional} {s : Finset B.MomentEquation}

def meanData (M : Functional) (s : Finset B.MomentEquation) (x : Fit) : (↥s → ℂ) × ℝ :=
  (fun q => B.momentError M q.val (x 0) (x 1) (x 2) 1,Moment.cost M x)

lemma meanData_continuous (M : Functional) (s : Finset B.MomentEquation) :
    Continuous (B.meanData M s) :=
  (continuous_pi fun q : ↥s => (B.moment_row M q.val).at_one).prodMk (cost_continuous M)

lemma meanData_zero (M : Functional) (s : Finset B.MomentEquation) (x : Fit) :
    B.meanData M s x = 0 ↔
      (∀ q ∈ s, B.momentError M q (x 0) (x 1) (x 2) 1 = 0) ∧ Moment.cost M x = 0 := by
  simp only [meanData,Prod.mk_eq_zero,funext_iff,Pi.zero_apply,Subtype.forall]

theorem mean_inactive (h : Moment.Represents P T 6 M)
    (hw : ∀ᵐ a ∂P, IsWightman (T a)) (hs : B.DeterminesMean M s) :
    Escape.Inactive (B.meanData M s) 0 := by
  intro x u he hx hu a c
  have ht : Moment.cost M u = 0 := cost_at_zero (continuous_snd.continuousAt.tendsto.comp he) hx hu
  have hz : ∀ q, B.momentError M q (u 0) (u 1) (u 2) 0 = 0 := by
    apply (hs _ _ _ _).mp
    intro q hq
    exact (B.moment_row _ q).at_zero
      (tendsto_pi_nhds.mp (continuous_fst.continuousAt.tendsto.comp he) ⟨q,hq⟩) hx hu
  exact Prod.ext (funext fun q : ↥s => B.moment_mix h hw q.val a u c 1 ht hz)
    (h.cost_invisible hw _ _ ht _)

def MeanFit (M : Functional) (s : Finset B.MomentEquation) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : RationalFit, ‖B.meanData M s (rationalFit x)‖ < ε

theorem mean_attain (h : Moment.Represents P T 6 M)
    (hw : ∀ᵐ a ∂P, IsWightman (T a)) (hs : B.DeterminesMean M s) (hf : B.MeanFit M s) :
    ∃ x, B.meanData M s x = 0 := by
  have hc : 0 ∈ closure (Set.range (B.meanData M s)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨x,hx⟩ := hf ε hε
    exact ⟨_,⟨rationalFit x,rfl⟩,by rw [dist_zero_left]; exact hx⟩
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose x he using hy
  have heq : B.meanData M s ∘ x = y := funext he
  rw [← heq] at ht
  exact Escape.attain (B.meanData_continuous _ _) (B.mean_inactive h hw hs) ht

end ChargeLimit.Physical.TestFamily
