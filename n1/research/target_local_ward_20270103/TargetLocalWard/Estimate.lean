import TargetLocalWard.Cut
import TargetLocalWard.Kernel
import TargetLocalWard.Response

/-! A finite row criterion for the short scalar. All period dependence is displayed and the same patch and gauge reading are used at every order. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+} {ρ : Chart N}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P : Set (Edge N)} {f : GaugeField N → Y}
variable {I : Type*} [Fintype I]

theorem short_scalar (ρ : Chart N) (inv : ∀ g U, f (gaugeTransform g U) = f U)
    (dep : ∀ U V, (∀ e ∈ P, U e = V e) → f U = f V) (h0 : f 1 = 0)
    (b : Lattice N) {n : ℕ} (hn : n < N.val)
    (box : ∀ e ∈ P, (e.1 e.2 - b e.2).val < n)
    (A : Fin 3 → Edge N → I → ℝ) (D : Fin 3 → Fin 4 → I → ℝ)
    {L C M : ℝ} (hL : 1 ≤ L) (hc : 0 ≤ C) (hcl : C ≤ L)
    (hA : ∀ a e, ∑ i, ‖A a e i‖ ≤ C / L)
    (hD : ∀ a, ∀ e ∈ P, ∑ i, ‖A a e i - D a e.2 i‖ ≤ C / L ^ 2)
    (hd : ∀ z, ‖z‖ ≤ 1 → ContDiffAt ℝ 6 (readField ρ f) (fromRows A z))
    (h2 : ‖hess (readField ρ f)‖ ≤ M)
    (hh : ∀ k : ℕ, 3 ≤ k → k ≤ 6 → ∀ z, ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (readField ρ f) (fromRows A z)‖ ≤ M) :
    ‖iteratedFDeriv ℝ 2 (readField ρ f ∘ fromRows A) 0‖ ≤ M * C ^ 2 / L ^ 4 ∧
      ∀ k : ℕ, k ≤ 6 → ∀ z, ‖z‖ ≤ 1 →
        ‖iteratedFDeriv ℝ k (readField ρ f ∘ fromRows A) z‖ ≤ (C ^ 3 + C ^ 2) * M / L ^ 3 := by
  have h := of_invariant (ρ:=ρ) inv dep
  have lift := lift_interval b n hn box
  have osc := fromRows_osc D hD
  have pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have m0 : 0 ≤ M := (norm_nonneg (hess (readField ρ f))).trans h2
  constructor
  · have hzero : ContDiffAt ℝ 6 (readField ρ f) 0 := by simpa using hd 0 (by simp)
    refine (quadratic h lift hzero (by positivity) osc).trans ?_
    refine (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans ?_
    rw [div_pow,← pow_mul,mul_div_assoc]
  · intro k hk z hz
    exact (response h lift h0 hd (fromRows_le (by positivity) hA)
      ((div_le_one pos).mpr hcl) (by positivity) osc h2 hh hk z hz).trans
        (physical_scale hL m0)

end
end TargetLocalWard

#print axioms TargetLocalWard.short_scalar
