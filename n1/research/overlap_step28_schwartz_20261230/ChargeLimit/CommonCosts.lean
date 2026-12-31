import ChargeLimit.FatouSelection

/-! For countably many families with a common first moment bound,
extract a single subsequence with a finite bound for each family. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Selection
variable {a b x y d k V : ℝ} {r e : ℝ → ℝ}

lemma geometric_cost (n : ℕ) : (∑ j ∈ Finset.range n, (1/2:ℝ)^j) ≤ 2 := by
  have he : (∑ j ∈ Finset.range n, (1/2:ℝ)^j) = 2 - 2*(1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem common_costs {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → ℕ → X → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hp : ∀ n j x, 0 ≤ f n j x) (hi : ∀ n j, Integrable (f n j) μ)
    (hb : ∀ n j, (∫ x, f n j x ∂μ) ≤ C) :
    ∀ᵐ x ∂μ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ j, BddAbove (range (fun n => f (σ n) j x)) := by
  let g (n j : ℕ) (x : X) := (1/2:ℝ)^j * f n j x
  have hgp (n j : ℕ) (x : X) : 0 ≤ g n j x :=
    mul_nonneg (by positivity) (hp n j x)
  have hgi (n j : ℕ) : Integrable (g n j) μ := (hi n j).const_mul _
  let u (n : ℕ) (x : X) := ∑ j ∈ Finset.range (n+1), g n j x
  have hu (n) : (∫ x, u n x ∂μ) ≤ 2*C := by
    unfold u
    rw [integral_finsetSum _ (fun j _ => hgi n j)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (geometric_cost (n+1)) hc)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold g
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb n j) (by positivity)
  have hiu (n) : Integrable (u n) μ := integrable_finsetSum _ fun j _ => hgi n j
  have hpu (n x) : 0 ≤ u n x := Finset.sum_nonneg fun j _ => hgp n j x
  filter_upwards [bounded_subsequence hpu hiu hu] with x hx
  obtain ⟨R,_,σ,hσ,hs⟩ := hx
  refine ⟨σ,hσ,fun j => ?_⟩
  apply IsBoundedUnder.bddAbove_range
  refine ⟨R / (1/2:ℝ)^j,?_⟩
  change ∀ᶠ n in atTop, f (σ n) j x ≤ R / (1/2:ℝ)^j
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (Finset.single_le_sum (f:=fun i => g (σ n) i x) (fun i _ => hgp _ i _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hn.trans (hσ.id_le n))))).trans (hs n)

end ChargeLimit.Selection
