import ChargeLimit.OptAction

/-! Bounded normalized action forces compactness of the entire rooted array of secants at fixed period. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Forest (linkSq)
open Force (chord)

def Quadratic (f : ℝ → ℝ) :=
  ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] 0, f t / t^2 ≤ C

lemma bounded {f : ℝ → ℝ} {b : ℝ}
    (h : Tendsto (fun t => f t / t^2) (𝓝[≠] 0) (𝓝 b)) : Quadratic f :=
  ⟨b+1,h.eventually (ge_mem_nhds (by linarith))⟩

theorem data_bound (k : Tangent U A) : Quadratic (fun t => linkSq chord (U t)) := by
  have he := tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun x _ => Tree.chord (k x i)))
  simp only [← Finset.sum_div] at he
  exact bounded he

def Rooted (U : ℝ → GaugeField N) (u : ℝ → GaugeField (N*2)) :=
  ∀ᶠ t in 𝓝[≠] 0, Forest.Fixed (u t) ∧ fermionLinks (u t) = U t

lemma Rooted.control (hr : Rooted U u) (k : Tangent U A)
    (h : Quadratic (fun t => Tree.wilson (u t))) :
    Quadratic (fun t => linkSq chord (u t)) := by
  obtain ⟨C,hc⟩ := data_bound k
  obtain ⟨B,hb⟩ := h
  refine ⟨64 * B + 16 * C,?_⟩
  filter_upwards [hr,hc,hb] with t ht hc hb
  have he := Forest.control ht.1
  rw [ht.2] at he
  refine (div_le_div_of_nonneg_right he (sq_nonneg t)).trans ?_
  rw [add_div,mul_div_assoc,mul_div_assoc]
  exact add_le_add (by gcongr) (by gcongr)

lemma link_table (U : ℝ → GaugeField N) (t : ℝ) (e : Lattice N × Fin 4) :
    ‖table U t e‖ ^ 2 ≤ linkSq chord (U t) / t^2 := by
  rw [table,secant,norm_smul,norm_inv,Real.norm_eq_abs,mul_pow,inv_pow,sq_abs,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (Forest.link_le _ e) (sq_nonneg _)

theorem compact (h : Quadratic (fun t => linkSq chord (U t))) :
    ∃ S : Set (ArrayQ N), IsCompact S ∧ ∀ᶠ t in 𝓝[≠] 0, table U t ∈ S := by
  obtain ⟨C,hc⟩ := h
  letI : ProperSpace (ArrayQ N) := FiniteDimensional.proper ℝ _
  refine ⟨Metric.closedBall 0 (Real.sqrt C),isCompact_closedBall _ _,?_⟩
  filter_upwards [hc] with t ht
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg C)]
  exact fun e => Real.le_sqrt_of_sq_le ((link_table U t e).trans ht)

end ChargeLimit.Optimum
