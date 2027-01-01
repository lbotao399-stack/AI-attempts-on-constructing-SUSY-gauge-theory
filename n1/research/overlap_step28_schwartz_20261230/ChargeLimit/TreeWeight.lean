import ChargeLimit.TreeCollar
import ChargeLimit.TreeAction

/-! On an actual positive neighborhood, the logarithm of the weight splits into the analytic trace terms. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {c : SU2 → ℝ} (K : Force.Collar c) {β : ℝ}

def active (U : GaugeField (N*2)) (c : SU2 → ℝ) :=
  ∀ p : Force.Face N, 0 < c (Force.loop p U)

def realFace (β : ℝ) (c : SU2 → ℝ) (g : SU2) :=
  Real.exp (β/2 * Force.tr g) * c g

lemma weight_eq (U : GaugeField (N*2)) (β : ℝ) (c : SU2 → ℝ) :
    wilsonWeight β c U = ∏ p ∈ Force.faces N, realFace β c (Force.loop p U) := by
  rw [Force.faces,Finset.prod_filter]; rfl

lemma log_split (β : ℝ) {U : GaugeField (N*2)} (h : active U c) :
    Real.log (wilsonWeight β c U) = ∑ p ∈ Force.faces N, logFace K β (Force.tr (Force.loop p U)) := by
  rw [weight_eq,Real.log_prod (f:=fun p => realFace β c (Force.loop p U))
    (fun p _ => (mul_pos (Real.exp_pos _) (h p)).ne')]
  apply Finset.sum_congr rfl
  intro p _
  rw [realFace,Real.log_mul (Real.exp_pos _).ne' (h p).ne',Real.log_exp,K.eq,logFace]

lemma log_cold (N : ℕ+) (β : ℝ) :
    Real.log (wilsonWeight β c (1:GaugeField (N*2))) =
      ∑ _p ∈ Force.faces N, logFace K β 2 := by
  have hc : active (1 : GaugeField (N*2)) c :=
    fun p => by simpa [Force.loop,plaquette] using K.valid.one
  rw [log_split K β hc]
  simp [Force.loop,plaquette,Force.tr]

include K in
theorem Tangent.near (h : Tangent u D) : ∀ᶠ t in 𝓝[≠] 0, active (u t) c := by
  refine eventually_all.mpr fun p => ?_
  have he := (K.smooth.continuous.tendsto 2).comp (trace_limit (h.loop p))
  filter_upwards [he.eventually (lt_mem_nhds (top K))] with t ht
  rw [K.eq]
  exact ht

end ChargeLimit.Tree
