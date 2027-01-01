import ChargeLimit.OptCollar
import ChargeLimit.OptFiber

/-! Positive-weight support and a lower bound on the exact logarithmic cost at large beta. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {P : GaugeField N} {R S : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ}

variable (K : Force.Collar c)

lemma cold_positive (hc : IsCutoff c) (N : ℕ+) (β : ℝ) :
    0 < wilsonWeight β c (1 : GaugeField (N*2)) := by
  rw [Tree.weight_eq]
  refine Finset.prod_pos fun p _ => mul_pos (Real.exp_pos _) ?_
  simpa [Force.loop,plaquette] using hc.one

lemma positive_face (hc : IsCutoff c) (h : 0 < wilsonWeight β c R)
    (p : Force.Face N) (hp : p ∈ Force.faces N) :
    0 < c (Force.loop p R) := by
  rw [Tree.weight_eq] at h
  have hn := Finset.prod_ne_zero_iff.mp h.ne' p hp
  exact lt_of_le_of_ne (hc.nonneg _) (Ne.symm (right_ne_zero_of_mul hn))

lemma log_positive (h : 0 < wilsonWeight β c R) :
    Real.log (wilsonWeight β c R) =
      ∑ p ∈ Force.faces N, Tree.logFace K β (Force.tr (Force.loop p R)) := by
  have hp := positive_face K.valid h
  rw [Tree.weight_eq,Real.log_prod (f:=fun p => Tree.realFace β c (Force.loop p R))
    (fun p h' => (mul_pos (Real.exp_pos _) (hp p h')).ne')]
  refine Finset.sum_congr rfl fun p h' => ?_
  rw [Tree.realFace,Real.log_mul (Real.exp_pos _).ne' (hp p h').ne',Real.log_exp,K.eq,
    Tree.logFace]

structure Large (β : ℝ) : Prop where
  positive : 0 < β
  factor : 0 < Tree.factor K β
  supports : Supports K β

theorem large : ∀ᶠ β in atTop, Large K β := by
  filter_upwards [eventually_gt_atTop 0,(Tree.factor_limit K).eventually
    (lt_mem_nhds zero_lt_one),supports K] with β hp hz hs
  exact ⟨hp,hz,hs⟩

theorem reserve (hb : Large K β) (h : 0 < wilsonWeight β c R) :
    Tree.wilson R ≤ 2 * Tree.rate β c R := by
  have hh := Finset.sum_le_sum (s:=Force.faces N) (fun p hp =>
    plane_reserve K hb.supports (Force.loop p R) (positive_face K.valid h p hp))
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib] at hh
  rw [Tree.wilson,Force.action,Tree.rate,Tree.log_cold K,log_positive K h]
  have hp := hb.positive
  field_simp
  linarith

end ChargeLimit.Optimum
