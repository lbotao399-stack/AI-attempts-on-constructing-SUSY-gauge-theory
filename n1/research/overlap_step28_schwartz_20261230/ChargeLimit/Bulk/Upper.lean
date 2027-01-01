import ChargeLimit.Bulk.Pure

/-! Pure pressure upper bound. The excess inverse ninth power of the radius has no volume dependence. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

theorem upper (hc : IsCutoff c) :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ (N : ℕ+) (β r : ℝ),
      0 < β → 0 < r → β*r^2 = 1 → r ≤ d →
        Minor.bosonic N β c * r^9 ≤ fieldFactor N β * (B*r^144)^count N := by
  obtain ⟨K⟩ := Force.collar hc
  obtain ⟨d,C,hd,hc₁,hg⟩ := gaussian_bound
  have hp : 0 < C := zero_lt_one.trans_le hc₁
  have hk := K.pos
  refine ⟨d,K.C^96 * C^48,hd,by positivity,?_⟩
  intro N β r hb hr hu ht
  have he := pow_le_pow_left₀ (Gibbs.gaussian_pos _) (hg β r hb hr hu ht)
    (3 * (vertices (N*2)).card)
  have ha := (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ r^9)).trans
    (exponent hc₁ hr N)
  have hf := factor_pos N β
  refine (mul_le_mul_of_nonneg_right (pure_upper N K hb) (by positivity)).trans ?_
  rw [mul_assoc (fieldFactor _ _ * _),pow_mul,mul_assoc (K.C ^ _),mul_pow (K.C ^ _),← mul_assoc (fieldFactor _ _) ((K.C^96)^count N) ((C^48*r^144)^count N)]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

end ChargeLimit.Bulk
