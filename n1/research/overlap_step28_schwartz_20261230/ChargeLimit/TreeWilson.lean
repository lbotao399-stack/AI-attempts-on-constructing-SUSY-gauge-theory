import ChargeLimit.TreeWeight
import ChargeLimit.TreeMinimum

/-! Quadratic coefficient of the logarithm of the complete cutoff weight on the prescribed fine curve. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {c : SU2 → ℝ} (K : Force.Collar c) {β : ℝ}

def rate (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :=
  (4/β)*(Real.log (wilsonWeight β c (1:GaugeField (N*2))) - Real.log (wilsonWeight β c U))

def HasRate (β : ℝ) (c : SU2 → ℝ) (u : ℝ → GaugeField (N*2)) (r : ℝ) :=
  (∀ᶠ t in 𝓝[≠] 0, 0 < wilsonWeight β c (u t)) ∧
  Tendsto (fun t => rate β c (u t) / t^2) (𝓝[≠] 0) (𝓝 r)

theorem Tangent.weight (h : Tangent u D) (hb : β ≠ 0) :
    HasRate β c u (factor K β * (kinetic D / 4)) := by
  have ht := Tangent.near K h
  constructor
  · filter_upwards [ht] with t he
    rw [weight_eq]
    exact Finset.prod_pos fun p _ => mul_pos (Real.exp_pos _) (he p)
  have hlim := (tendsto_finsetSum (Force.faces N)
    (fun p _ => cost_face K (h.loop p) β)).const_mul (4/β)
  rw [← Finset.mul_sum,← Finset.sum_div] at hlim
  rw [factor,← total]
  have hk (X : ℝ) : (1+2*shift K / β)*(2*X/4) = 4/β*((β/2+shift K)*(X/4)) := by
    field_simp
    ring
  rw [hk]
  refine hlim.congr' ?_
  filter_upwards [ht] with t he
  simp only [rate,log_cold K,log_split K _ he,← Finset.sum_div,
    Finset.sum_sub_distrib,mul_div_assoc]

theorem factor_limit : Tendsto (factor K) atTop (𝓝 1) := by
  unfold factor
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=2*shift K)).div_atTop (tendsto_id (α:=ℝ)))

end ChargeLimit.Tree
