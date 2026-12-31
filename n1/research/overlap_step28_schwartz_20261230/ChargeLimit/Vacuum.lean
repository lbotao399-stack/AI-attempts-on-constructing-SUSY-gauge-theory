import ChargeLimit.Spatial
import ChargeLimit.Commutator

/-!
For a fixed clock, the vector J_R Ω need not have a weak limit on the
Hilbert space. Only its pairing with vectors created by Schwartz words is
taken to the limit. First localize the *bra*, then use the spatial estimate.
-/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {E : Scale D} {T : Shifts H}

def VacuumBound (T : Shifts H) (v : ℕ → H) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, T.Modulus (v n) (C / √(length n))

theorem VacuumBound.local {x y v : ℕ → H} (hv : VacuumBound T v)
    {d M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M) (hm : ∀ n, ‖x n‖^2 + ‖y n‖^2 ≤ M^2)
    (hl : ∀ n, T.Separated (d * radius n) (x n) (y n) ∨ ⟪x n,v n⟫_ℂ = 0) :
    Tendsto (fun n => ⟪x n,v n⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := hv
  have ht : Tendsto (fun n => M * 4 * d * C * (radius n / √(length n))) atTop (𝓝 0) := by
    simpa using ratio_zero.const_mul (M * 4 * d * C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  have hr := radius_pos n
  rcases hl n with hs | he
  · refine (T.spatial_estimate (mul_nonneg hd hr.le) hM (by positivity) hs (hm n)
      (h n)).trans_eq ?_
    ring
  · rw [he,norm_zero]
    positivity

/-- Restore the exact uncut test word. No uniform bound on v is used.
The second word is the adjoint partner of the first. -/
theorem VacuumBound.schwartz {x y : D} {p q v : ℕ → D} (hv : VacuumBound T fun n => (v n : H))
    (hv' : E.Moderate v) (hp : E.Small fun n => p n - x) (hq : E.Small fun n => q n - y)
    {d : ℝ} (hd : 0 ≤ d)
    (hl : ∀ n, T.Separated (d * radius n) (p n) (q n) ∨ ⟪(p n:H),(v n:H)⟫_ℂ = 0) :
    Tendsto (fun n => ⟪(x:H),(v n:H)⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨A,hA,hp'⟩ := hp.near_const
  obtain ⟨B,hB,hq'⟩ := hq.near_const
  have hm (n : ℕ) : ‖(p n:H)‖^2 + ‖(q n:H)‖^2 ≤ (A+B)^2 := by
    change ‖p n‖^2 + ‖q n‖^2 ≤ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hp' n) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hq' n) 2]
  have hcut := hv.local hd (add_nonneg hA hB) hm hl
  have hg : Growth fun n => ‖(v n:H)‖ := (hv' E.root).mono fun n => E.base _
  have hs : Rapid fun n => ‖⟪(p n:H) - (x:H),(v n:H)⟫_ℂ‖ :=
    (hp.norm.mul_growth (fun _ => norm_nonneg _) hg).mono fun n => norm_inner_le_norm _ _
  have he := tendsto_zero_iff_norm_tendsto_zero.mpr (hs.vanish fun _ => norm_nonneg _)
  simpa only [inner_sub_left, sub_sub_cancel, sub_zero] using hcut.sub he

/-- The missing term between the commutator and the charge is exactly a
vacuum matrix element, with the adjoint of A on the bra. -/
theorem weak_of_bracket {J : ℕ → Module.End ℂ D} {A Astar B : Module.End ℂ D} {s : ℂ}
    {Ω : D} {x : H}
    (hadj : ∀ ψ χ : D, ⟪(Astar ψ:H),(χ:H)⟫_ℂ = ⟪(ψ:H),(A χ:H)⟫_ℂ)
    (hc : Tendsto (fun n => (bracket (J n) A s Ω : H)) atTop (𝓝 x))
    (hv : Tendsto (fun n => ⟪(Astar (B Ω) : H),(J n Ω:H)⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun n => ⟪(B Ω:H),(J n (A Ω):H)⟫_ℂ) atTop (𝓝 ⟪(B Ω:H),x⟫_ℂ) := by
  have he (n : ℕ) :
      ⟪(B Ω:H),(bracket (J n) A s Ω : H)⟫_ℂ + s * ⟪(Astar (B Ω):H),(J n Ω:H)⟫_ℂ =
        ⟪(B Ω:H),(J n (A Ω):H)⟫_ℂ := by
    rw [hadj]
    simp only [bracket, Submodule.coe_sub, Submodule.coe_smul_of_tower, inner_sub_right,
      inner_smul_right, sub_add_cancel]
  have ht := ((tendsto_const_nhds (x := (B Ω:H))).inner (𝕜 := ℂ) hc).add (hv.const_mul s)
  simpa only [he, mul_zero, add_zero] using ht

end ChargeLimit
