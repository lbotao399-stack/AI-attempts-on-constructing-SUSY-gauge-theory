import ChargeLimit.RelativeCost

/-! Closedness of all three estimates, including every free trace test. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Relative

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
variable {N : ℕ+} {cut : Lattice N} {A B C D E F X Y : FieldOp N} {a b c : ℝ}

variable {r : Icc (0:ℝ) 1}
variable {ι : Type*} {l : Filter ι} [l.NeBot]
  {U V : ι → FieldOp N} {f : ι → ℝ}

lemma limit_clean (h : Tendsto U l (𝓝 A)) (k : ∀ i, Clean (U i)) : Clean A := by
  intro p q hp
  have hc : Continuous (fun E : FieldOp N => E p q) := by fun_prop
  refine tendsto_nhds_unique ((hc.tendsto A).comp h) ?_
  exact tendsto_const_nhds.congr (fun i => (k i p q hp).symm)

lemma limit_free (h : Tendsto U l (𝓝 A)) (k : ∀ i, Free cut (U i)) : Free cut A := by
  refine ⟨limit_clean h (fun i => (k i).color),?_⟩
  let G := green cut * star (green cut)
  change G * A = A * G
  exact tendsto_nhds_unique (h.const_mul G)
    ((h.mul_const G).congr (fun i => (k i).covariance.eq.symm))

theorem limit_bound (h : Tendsto U l (𝓝 E)) (hf : Tendsto f l (𝓝 a))
    (k : ∀ i, Bound cut (U i) (f i)) : Bound cut E a := by
  constructor
  · exact le_of_tendsto_of_tendsto' ((Schatten.continuous.tendsto E).comp h)
      hf (fun i => (k i).size)
  · exact le_of_tendsto_of_tendsto'
      ((Schatten.continuous.tendsto _).comp (h.mul_const (green cut)))
      hf (fun i => (k i).relative)
  intro X Y hx hy
  have hc : Continuous (fun E : FieldOp N => Matrix.trace (E * (X * green cut * Y))) :=
    (continuous_id.mul continuous_const).matrix_trace
  exact le_of_tendsto_of_tendsto' ((hc.norm.tendsto E).comp h)
    (hf.mul_const (‖X‖ * ‖Y‖)) fun i => (k i).test X Y hx hy

theorem limit_cost (h : Tendsto U l (𝓝 A)) (k : Tendsto V l (𝓝 B))
    (hf : Tendsto f l (𝓝 a)) (m : ∀ i, Cost cut r (U i) (V i) (f i)) :
    Cost cut r A B a :=
  ⟨limit_free k (fun i => (m i).base),
    le_of_tendsto_of_tendsto' k.norm hf (fun i => (m i).norm),
    limit_bound (h.sub k) ((hf.sub k.norm).const_mul r.val) (fun i => (m i).change)⟩

end ChargeLimit.Relative
