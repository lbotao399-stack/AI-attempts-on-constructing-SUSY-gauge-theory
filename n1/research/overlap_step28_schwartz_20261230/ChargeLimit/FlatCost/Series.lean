import ChargeLimit.FlatCost.Algebra

/-! Closedness and summation of budget estimates in the ambient matrix topology. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatCost

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
open scoped NNReal
variable {N : ℕ+} {cut : Paper.Lattice N} {A B C D E F X Y : FieldOp N}
  {a b c d : ℝ} {r : ℝ≥0}

variable {ι : Type*} {l : Filter ι} [l.NeBot] {U V : ι → FieldOp N} {f : ι → ℝ}

theorem limit_budget (h : Tendsto U l (𝓝 E)) (hf : Tendsto f l (𝓝 a))
    (k : ∀ i, Budget cut r (U i) (f i)) : Budget cut r E a := by
  refine ⟨ge_of_tendsto' hf (fun i => (k i).pos),?_,?_,?_⟩
  · exact le_of_tendsto_of_tendsto' ((Schatten.continuous.tendsto E).comp h)
      (hf.const_mul (r:ℝ)) (fun i => (k i).size)
  · exact le_of_tendsto_of_tendsto'
      ((Schatten.continuous.tendsto _).comp (h.mul_const (green cut)))
      (hf.const_mul (r:ℝ)) (fun i => (k i).relative)
  intro X Y hx hy
  have hc : Continuous (fun E : FieldOp N => Matrix.trace (E * (X * green cut * Y))) :=
    (continuous_id.mul continuous_const).matrix_trace
  exact le_of_tendsto_of_tendsto' ((hc.norm.tendsto E).comp h)
    ((hf.const_mul ((r:ℝ)^2)).mul_const (‖X‖ * ‖Y‖)) fun i => (k i).test X Y hx hy

theorem limit_cost (h : Tendsto U l (𝓝 A)) (k : Tendsto V l (𝓝 B))
    (hf : Tendsto f l (𝓝 a)) (m : ∀ i, Cost cut r (U i) (V i) (f i)) :
    Cost cut r A B a :=
  ⟨Relative.limit_free k (fun i => (m i).free),
    limit_budget (h.sub k) (hf.sub (h.norm.max k.norm)) (fun i => (m i).delta)⟩

lemma Cost.zero (cut : Lattice N) (r : ℝ≥0) : Cost cut r 0 0 0 := by
  have h := (one cut r).scale (0:ℂ)
  simpa using h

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

end ChargeLimit.FlatCost
