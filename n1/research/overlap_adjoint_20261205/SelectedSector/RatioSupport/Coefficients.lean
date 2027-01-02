import RatioSupport.Scales

/-! The uniform envelope bounds the original square-root price and the full linear or quadratic exponent, with repeated endpoints retained. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {x y z : Site m} {r H : ℕ}
variable {G : Type} (cell : G → Site m)
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix
open WindowJets (Geometry Bounds decay)
variable {I Γ : Type} {σ α τ u a b M B L D K : ℝ} {A : Matrix G G ℝ}
variable (loc : I ↪ G) {S P : ℝ}
variable [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] {V : ℝ}
open WindowJets (discrepancy)
variable {g g₀ c T t R : ℝ} {β : ℂ} {O : NativeWindowRoster G} {j : G → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem dominates (hc : 0 < c) (h0 : 0 < g₀) (hg : c*g₀ ≤ g)
    (hβ : ‖β*(g:ℂ)^2‖ ≤ D) (hs : g₀⁻¹ * Real.exp (-(σ/50)*R) ≤ 1)
    (ht : 0 ≤ t) (lt : t ≤ 1) (hT : 0 ≤ T)
    (v : RatioWords.Entries A O j (separation cell) σ M (M*discrepancy σ (R/25) M B)
      (t*(M*discrepancy σ (R/25) M B*T)))
    (q : RatioLabel G I) : ratioPrice A O j β g loc q ≤ uniform cell loc σ R D c M B T q := by
  cases q with
  | linear i =>
    exact (RatioWords.linear v β g loc i).trans (linPrice hc h0 hg hβ hs ht lt hT)
  | quadratic i k x l =>
    have h := RatioWords.quadratic v β g loc i k x l
    rw [residual] at h
    refine h.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (RatioWords.scale hc h0 hg hβ).2) ?_)
    exact RatioWords.nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
      (fun _ _ => mul_nonneg (by positivity) (Real.exp_nonneg _)) _ _ _

omit [Fintype I] [DecidableEq I] in
theorem pointwise (hc : 0 < c) (h0 : 0 < g₀) (hg : c*g₀ ≤ g)
    (hβ : ‖β*(g:ℂ)^2‖ ≤ D) (hs : g₀⁻¹ * Real.exp (-(σ/50)*R) ≤ 1)
    (ht : 0 ≤ t) (lt : t ≤ 1) (hT : 0 ≤ T)
    (v : RatioWords.Entries A O j (separation cell) σ M (M*discrepancy σ (R/25) M B)
      (t*(M*discrepancy σ (R/25) M B*T)))
    (q : RatioLabel G I) (z : I → ℝ) :
    ‖ratioExponent A O j β g loc z q‖ ≤
      uniform cell loc σ R D c M B T q ^ 2 * (1 + ((ratioEndpoints q).map (fun i => (z i)^2)).sum) := by
  refine (actualRatioExponent_bound A O j β g loc z q).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (dominates cell loc hc h0 hg hβ hs ht lt hT v q) 2) ?_)
  cases q <;> simp only [ratioEndpoints,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil] <;> positivity

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.dominates
#print axioms XuGap.RatioSupport.pointwise
