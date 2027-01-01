import ChargeLimit.RelativeClosed

/-! Finite and convergent series of perturbations. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Relative

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
variable {N : ℕ+} {cut : Lattice N} {A B C D E F X Y : FieldOp N} {a b c : ℝ}

variable {r : Icc (0:ℝ) 1}

lemma Cost.zero (cut : Lattice N) (r : Icc (0:ℝ) 1) : Cost cut r 0 0 0 := by
  have h := (one cut r).scale (0:ℂ)
  simpa using h

variable {ι : Type*} {U V : ι → FieldOp N} {f : ι → ℝ}

theorem Cost.sum (s : Finset ι) (h : ∀ i, Cost cut r (U i) (V i) (f i)) :
    Cost cut r (∑ i ∈ s, U i) (∑ i ∈ s, V i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero cut r
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

theorem Cost.series (h : ∀ i, Cost cut r (U i) (V i) (f i))
    (hu : HasSum U A) (hv : HasSum V B) (hf : HasSum f a) : Cost cut r A B a :=
  limit_cost (U:=fun s : Finset ι => ∑ i ∈ s, U i)
    (V:=fun s => ∑ i ∈ s, V i) (f:=fun s => ∑ i ∈ s, f i)
    (l:=atTop) hu hv hf fun s => sum s h

end ChargeLimit.Relative
