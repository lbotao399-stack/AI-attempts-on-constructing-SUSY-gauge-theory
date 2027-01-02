import TargetThinPolynomials.Labels

/-! An integer separation on the original grid, increasing at a fixed positive rate. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
open Filter Topology
variable {z : ℕ → ℝ}
def margin (d δ : ℝ) (N : ℕ+) := ⌈δ / (2*d) * N⌉₊

theorem margin_ge (d δ : ℝ) (N : ℕ+) :
    δ / (2*d) * N ≤ margin d δ N := Nat.le_ceil _

theorem margin_pos {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (N : ℕ+) :
    0 < margin d δ N := by
  exact_mod_cast (lt_of_lt_of_le (by positivity) (margin_ge d δ N) : (0:ℝ) < (margin d δ N : ℝ))

theorem margin_safe {δ ξ : ℝ} (hd : 0 < p m) (hξ : 0 < ξ) (hδ : ξ < δ)
    (hn : Tendsto (fun n => (K m n : ℝ)) atTop atTop) (t : ℕ) :
    ∀ᶠ n in atTop, p m / K m n ≤ 1 ∧
      2 * (p m / K m n) * ((t + t + margin (p m) ξ (K m n) : ℕ) : ℝ) ≤ δ := by
  have ha : Tendsto (fun n => p m / K m n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hb : Tendsto (fun n => (2 * (p m / K m n)) * ((t:ℝ) + t + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (ha.const_mul 2).mul_const ((t:ℝ)+t+1)
  filter_upwards [ha.eventually (ge_mem_nhds zero_lt_one),
    hb.eventually (ge_mem_nhds (sub_pos.mpr hδ))] with n h₁ h₂
  refine ⟨h₁,?_⟩
  have h₃ : (margin (p m) ξ (K m n) : ℝ) ≤ ξ / (2 * p m) * K m n + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h₄ : 2 * (p m / K m n) * (ξ / (2 * p m) * K m n) = ξ := by
    field_simp
  push_cast
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ 2 * (p m / K m n))]

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.margin
#print axioms TargetThinPolynomials.margin_ge
#print axioms TargetThinPolynomials.margin_pos
#print axioms TargetThinPolynomials.margin_safe
