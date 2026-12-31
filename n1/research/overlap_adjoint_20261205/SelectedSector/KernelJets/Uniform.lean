import KernelJets.Displacement

/-! All derivative orders through K on a common ball. The exponential cost can be made arbitrarily small with one radius for the whole chart. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
open Filter Topology Metric
variable {r : ℝ} {f : E → ℂ}
variable {ι : Type} [Fintype ι] {s : Type}
    (Z : s → E → ι → ℝ) (dz : ∀ z, ContDiff ℝ K (Z z)) (hk : 1 ≤ K)
variable (F : s → E → ℂ) (smooth : ∀ z, ContDiff ℝ K (F z))
    (nz : ∀ z w, F z w ≠ 0) (one : ∀ z, F z u = 1)
    (hd : 0 ≤ D)
    (rel : ∀ᶠ w in 𝓝 u, ∀ z,
      priced K w (D * energy (Z z u)) 1 (fun a => F z a / F z w))

include hk smooth nz one hd rel in
theorem uniform {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝 u, ∀ z, priced K w (D*energy (Z z u))
      (Real.exp (δ * energy (Z z u))) (F z) := by
  obtain ⟨r,hr,bd⟩ := Metric.eventually_nhds_iff.mp rel
  have zero : (K : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  filter_upwards [ball_mem_nhds u hr,ball_mem_nhds u (show 0 < δ/(1+D) by positivity)]
    with w hw hc z
  have ep := energy_pos (Z z u)
  have d (x : E) (hx : x ∈ ball u r) (k : ℕ) (he : k ≤ K) :=
    absolute (nz z x) (smooth z) (bd hx z) (by positivity) k he
  have q := travel ((smooth z).differentiable zero) hw
    (D := D * energy (Z z u)) (fun x hx => by
      simpa only [norm_iteratedFDeriv_one,pow_one] using d x hx 1 hk)
  rw [one z,norm_one,one_mul] at q
  rw [mem_ball,dist_eq_norm,lt_div_iff₀ (by positivity)] at hc
  have hs : D*‖w-u‖ ≤ δ := by nlinarith [norm_nonneg (w-u)]
  refine ⟨smooth z,fun k he => (d w hw k he).trans
    (mul_le_mul_of_nonneg_left (q.trans (Real.exp_le_exp.mpr ?_)) (by positivity))⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hs ep.le

include hk dz smooth nz one hd in
theorem transported {δ : ℝ} (hδ : 0 < δ) (hb : 0 ≤ B)
    (speed : ∀ᶠ w in 𝓝 u, ∀ z, ‖iteratedFDeriv ℝ 1 (Z z) w‖ ≤ B)
    (cost : ∀ᶠ w in 𝓝 u, ∀ z,
      priced K w (D * energy (Z z w)) 1 (fun a => F z a / F z w)) :
    ∀ᶠ w in 𝓝 u, ∀ z, priced K w (D*(2 + 2*(Fintype.card ι:ℝ))*energy (Z z u))
        (Real.exp (δ * energy (Z z u))) (F z) := by
  refine uniform Z hk F smooth nz one (by positivity) ?_ hδ
  filter_upwards [nearby Z dz hk hb speed,cost] with w h p z
  have ep := energy_pos (Z z w)
  rw [mul_assoc]
  exact (p z).enlarge (by positivity) (mul_le_mul_of_nonneg_left (h z) hd) zero_le_one le_rfl

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.uniform
#print axioms XuGap.KernelJets.transported
