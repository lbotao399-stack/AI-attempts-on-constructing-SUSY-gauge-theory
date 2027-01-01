import ChargeLimit.Bulk.Cold

/-! Nonperturbative massless pressure lower bound in the paper measure at arbitrary volume. No comparison mass is introduced. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

theorem lower (hc : IsCutoff c) :
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ (N : ℕ+) (β r : ℝ),
      0 < β → 0 < r → β*r^2 = 1 → r ≤ d →
        fieldFactor N β * (A*r^144)^count N * r^3 ≤ Minor.fermionic N β c := by
  obtain ⟨D⟩ := cube_bound hc
  obtain ⟨d,C,hd,hc₁,hg⟩ := gaussian_bound
  have hp : 0 < C := zero_lt_one.trans_le hc₁
  have ha := D.good
  refine ⟨min D.radius d,D.value / (Real.exp 2 * C),lt_min D.pos hd,by positivity,?_⟩
  intro N β r hb hr hu ht
  obtain ⟨hD,hs⟩ := le_min_iff.mp ht
  have he := D.lower N hb.le hr hu.le hD
  have hk := cost_bound N hc₁ hr (hg β r hb hr hu hs)
  have hv := mul_le_mul_of_nonneg_right hk (Minor.comparison N β hc).1.le
  apply le_of_mul_le_mul_right _
    (by positivity : 0 < (Real.exp 2*C)^count N * (r^3)^(vertices N).card)
  rw [mul_comm (Minor.fermionic _ _ _)]
  refine le_trans ?_ (he.trans ((restore N hc hb hr hu).trans hv))
  rw [mul_assoc (fieldFactor N β),mul_assoc (fieldFactor N β),powers N (by positivity)]

end ChargeLimit.Bulk
