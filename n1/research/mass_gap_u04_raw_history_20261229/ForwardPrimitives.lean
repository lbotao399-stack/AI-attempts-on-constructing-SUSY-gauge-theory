import XuGap.ForwardCost

/-!
# Testing sufficiency on the primitive factors at a good prefix

A tag of weight zero does not require a prediction comparison.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRawBoundedRead944
open XuGap.OriginalCompleteRawJointMeasure851
namespace XuGap.Forward

variable {n m : ℕ} {S V O O' : Type} [MeasurableSpace S] [MeasurableSpace V]
    {A B T K : Type} [Fintype A] [Fintype B] [Fintype T] [Fintype K] {y : ℝ}
    [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)]
    (D : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) S O y)
    (D' : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) V O' y)
    (s : S) (v : V)

structure SameAt : Prop where
  sites : ∀ j a, D.s s (D.U s) j a = D'.s v (D'.U v) j a
  bonds : ∀ i e b, D.b s (D.U s) i e b = D'.b v (D'.U v) i e b
  trees : ∀ i j t, D.t s (D.U s) i j t = D'.t v (D'.U v) i j t
  prediction : ∀ R, wholeTagWeight D s R ≠ 0 → D.Q s R = D'.Q v R

variable {D D' s v}
omit [MeasurableSpace S] [MeasurableSpace V]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)] in
theorem SameAt.law (h : SameAt D D' s v) : conditional D s = conditional D' v := by
  have ht : ∀ R, wholeTagWeight D s R = wholeTagWeight D' v R := fun R => by
    simp only [wholeTagWeight,originalWholeWeight944,h.sites,h.bonds,h.trees]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  by_cases hz : wholeTagWeight D s z.1 = 0
  · simp only [wholeJointDensity,← ht,hz,zero_mul]
  · simp only [wholeJointDensity,← ht,h.prediction _ hz]

omit [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)] in
theorem ReadsThrough.same {p : S → V} (h : ReadsThrough D D' p) (x : S) :
    SameAt D D' x (p x) :=
  ⟨h.sites x,h.bonds x,h.trees x,fun R _ => h.prediction x R⟩

variable {r : XuGap.ActualU1FiniteRegulator} {mass ε : ℝ}
    {H : Law r.geometry.n S} {Y : Output r.geometry.n S} {p : S → V}

theorem Comparison.factors (h : Comparison r mass H Y p ε) (P : Policy D) (P' : Policy D')
    {E : Set V} (he : MeasurableSet E)
    (hp : ∀ x, p x ∉ E → SameAt D D' x (p x)) :
    Comparison r mass (H.raw D P) (Y.read Prod.fst measurable_fst) (Prod.map p id)
      (ε + 2 * ∫ s in p ⁻¹' E, fullRead r H Y 0 s ∂H.μ) :=
  h.raw P P' he fun x hx => (hp x hx).law

#print axioms XuGap.Forward.SameAt
#print axioms XuGap.Forward.SameAt.law
#print axioms XuGap.Forward.ReadsThrough.same
#print axioms XuGap.Forward.Comparison.factors

end XuGap.Forward
