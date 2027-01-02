import KernelJets.Segment

/-! One neighbourhood works for every point of an unbounded chart. The required radius depends on the velocity bound, never on the Gaussian position. -/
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

theorem displacement (a b : ι → ℝ) (h : ‖b-a‖ ≤ 1) :
    energy b ≤ (2 + 2*(Fintype.card ι:ℝ))*energy a := by
  have e (i : ι) : (b i)^2 ≤ 2*(a i)^2+2 := by
    have hi := (norm_le_pi_norm (b-a) i).trans h
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hi
    nlinarith [mul_nonneg (sub_nonneg.mpr hi.1) (sub_nonneg.mpr hi.2),
      sq_nonneg (b i - 2*a i)]
  have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => e i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at q
  have ha : 0 ≤ ∑ i, (a i)^2 := by positivity
  unfold energy
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) ha]

include dz hk in
theorem nearby (hb : 0 ≤ B)
    (speed : ∀ᶠ w in 𝓝 u, ∀ z, ‖iteratedFDeriv ℝ 1 (Z z) w‖ ≤ B) :
    ∀ᶠ w in 𝓝 u, ∀ z,
      energy (Z z w) ≤ (2+2*(Fintype.card ι:ℝ))*energy (Z z u) := by
  obtain ⟨r,hr,bd⟩ := Metric.eventually_nhds_iff.mp speed
  have zero : (K : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  filter_upwards [ball_mem_nhds u hr,ball_mem_nhds u (show 0 < 1/(1+B) by positivity)]
    with w hw hc z
  apply displacement
  have lim := (convex_ball u r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := Z z) (C := B) (fun x _ => (dz z).differentiable zero x)
    (fun x hx => by rw [← norm_iteratedFDeriv_one]; exact bd hx z)
    (mem_ball_self hr) hw
  rw [mem_ball,dist_eq_norm,lt_div_iff₀ (by positivity)] at hc
  exact lim.trans (by nlinarith [norm_nonneg (w-u)])

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.displacement
#print axioms XuGap.KernelJets.nearby
