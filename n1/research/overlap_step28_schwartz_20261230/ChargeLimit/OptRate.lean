import ChargeLimit.OptReserve
import ChargeLimit.OptTrial

/-! One-sided logarithmic comparison determines the complete rooted derivative. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {P : GaugeField N} {R S : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ}

variable (K : Force.Collar c)

lemma by_rate (hb : Large K β) (k : Tangent U A) (hr : Rooted U u) (hc : u 0 = 1)
    (hp : ∀ᶠ t in 𝓝[≠] 0, 0 < wilsonWeight β c (u t))
    (h : Trial (fun t => Tree.rate β c (u t)) (Tree.factor K β * (effective A / 4))) :
    Tangent u (Forest.optimum N A) := by
  apply automatic k hr hc
  · obtain ⟨C,hc⟩ := h.quadratic
    refine ⟨2*C,?_⟩
    filter_upwards [hp,hc] with t ht he
    have hq := div_le_div_of_nonneg_right (reserve K hb ht) (sq_nonneg t)
    rw [mul_div_assoc] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  intro l hl ha D hd
  have he := h.compare ha (hd.rate K ha hb.positive.ne')
  linarith [le_of_mul_le_mul_left he hb.factor]

lemma rate_mono (hb : 0 < β) (hp : 0 < wilsonWeight β c R)
    (hm : wilsonWeight β c R ≤ wilsonWeight β c S) :
    Tree.rate β c S ≤ Tree.rate β c R := by
  unfold Tree.rate
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log hp hm) _) (by positivity)

theorem Maximizes.initial (hb : Large K β) (h : Maximizes β c 1 R) :
    Forest.reduce R = 1 := by
  have he := h.2 1 (trivial N)
  have hp := cold_positive K.valid N β
  have hm := rate_mono hb.positive hp he
  have h0 : Tree.rate β c (1 : GaugeField (N*2)) = 0 := by simp [Tree.rate]
  have hw := reserve K hb (hp.trans_le he)
  exact Forest.isolated (Forest.fixed _) ((Forest.product _).trans h.1)
    ((Forest.reduce_wilson _).trans (le_antisymm (by linarith) (nonnegative R)))

lemma reduced_weight (hc : IsCutoff c) (β : ℝ) (R : GaugeField (N*2)) :
    wilsonWeight β c (Forest.reduce R) = wilsonWeight β c R :=
  (wilsonFamily N β hc).invariant (Forest.lift R) R

end ChargeLimit.Optimum
