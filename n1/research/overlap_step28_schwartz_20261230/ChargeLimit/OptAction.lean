import ChargeLimit.OptTrace

/-! The exact quadratic coefficient along every subfilter with a secant limit. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {c : SU2 → ℝ} (K : Force.Collar c) {β : ℝ}

lemma Velocity.loop (h : Velocity l u D) (ha : Approach l) (p : Force.Face N) :
    Flow l (fun t => Force.loop p (u t)) (Tree.flux D p) :=
  h.square ha _ _ _

theorem Velocity.action (h : Velocity l u D) (ha : Approach l) :
    Tendsto (fun t => Tree.wilson (u t) / t^2) l (𝓝 (kinetic D / 4)) := by
  have he := (tendsto_finsetSum (Force.faces N)
    (fun p _ => face_limit (h.loop ha p))).const_mul 4
  rw [← Finset.sum_div,show 4 * ((∑ p ∈ Force.faces N, Tree.lengthSq (Tree.flux D p)) / 8) =
    kinetic D / 4 by rw [← Tree.total]; ring] at he
  exact he.congr' (Eventually.of_forall fun t => by
    simp only [Tree.wilson,Force.action,← Finset.sum_div,mul_div_assoc])

include K in
lemma Velocity.near (h : Velocity l u D) (ha : Approach l) :
    ∀ᶠ t in l, Tree.active (u t) c := by
  refine eventually_all.mpr fun p => ?_
  have he := (K.smooth.continuous.tendsto 2).comp (trace_limit (h.loop ha p) ha)
  filter_upwards [he.eventually (lt_mem_nhds (Tree.top K))] with t ht
  rw [K.eq]
  exact ht

theorem Velocity.rate (h : Velocity l u D) (ha : Approach l) (hb : β ≠ 0) :
    Tendsto (fun t => Tree.rate β c (u t) / t^2) l (𝓝 (Tree.factor K β * (kinetic D / 4))) := by
  have he := (tendsto_finsetSum (Force.faces N)
    (fun p _ => logarithm K (h.loop ha p) ha β)).const_mul (4/β)
  rw [← Finset.mul_sum,← Finset.sum_div] at he
  rw [Tree.factor,← Tree.total]
  have hk (X : ℝ) : (1+2*Tree.shift K / β)*(2*X/4) =
      4/β*((β/2+Tree.shift K)*(X/4)) := by field_simp; ring
  rw [hk]
  refine he.congr' ?_
  filter_upwards [h.near K ha] with t ht
  simp only [Tree.rate,Tree.log_cold K,Tree.log_split K _ ht,← Finset.sum_div,
    Finset.sum_sub_distrib,mul_div_assoc]

end ChargeLimit.Optimum
