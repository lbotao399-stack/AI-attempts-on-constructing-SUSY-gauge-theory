import ChargeLimit.CouplingWindow

/-! A simultaneous finite-amplitude and finite-coupling estimate with the period as the only asymptotic variable. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.HardStep

open Screening (probe shape wilsonCost)
open Fluctuation (shift signedShift gaugeForm signedForm)
open Saddle.Matching (wilsonAt signedAt)
variable {i j : Fin 4} {β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {A : Tree.Links N}
open ComplexLink (length_sq length_nonneg)
variable {t : ℝ}
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ} {R : ℝ}
open Saddle.Matching (balance_pos)
open Gibbs (m m_pos)
variable {P δ K W B : ℝ}

def Regime (R W : ℝ) (N : ℕ+) (β t : ℝ) :=
  (m N:ℝ)^18 ≤ R * β ∧ |t| * (N.val:ℝ)^4 ≤ W

lemma large (hR : 0 < R) (hd : 0 < δ) (B W : ℝ) :
    ∃ n₀ : ℕ, ∀ {N : ℕ+}, n₀ ≤ N.val → 4 ≤ N.val ∧
      window R W < (N.val:ℝ)^2 * δ ∧ ∀ {β t : ℝ}, Regime R W N β t → B ≤ β := by
  obtain ⟨n₀,h⟩ := exists_nat_gt (max (window R W / δ) (R*B))
  refine ⟨max 4 n₀,?_⟩
  intro N n
  have hh : (n₀:ℝ) ≤ N.val := by exact_mod_cast (le_max_right 4 n₀).trans n
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (h.trans_le hh)
  have hn : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
  refine ⟨(le_max_left 4 n₀).trans n,(div_lt_iff₀ hd).mp
    (h₁.trans_le (le_self_pow₀ hn (by decide))),?_⟩
  intro β t hm
  exact le_of_mul_le_mul_left (h₂.le.trans ((period_le N).trans hm.1)) hR

theorem simultaneous (hc : IsCutoff c) (hR : 0 < R) (W : ℝ) :
    ∃ P : ℝ, 0 < P ∧ ∃ n₀ : ℕ, ∀ {N : ℕ+}, n₀ ≤ N.val → ∀ {β t : ℝ},
      Regime R W N β t → 4 ≤ N.val ∧ 1 ≤ β ∧
      budget N β t ≤ window R W ∧ Good β c P N t := by
  obtain ⟨δ,P,hd,hp,h⟩ := quantitative hc
  have hl := (Saddle.logs 18).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and (hl.and h))
  obtain ⟨n₀,h₀⟩ := large hR hd B W
  refine ⟨P,hp,n₀,?_⟩
  intro N n β t hr
  obtain ⟨hn,hh,hb⟩ := h₀ n
  obtain ⟨h1,h2,hu⟩ := hB β (hb hr)
  have he := bounded_budget h1 h2.le hr.1 hr.2
  obtain ⟨ha,ht⟩ := small h1 (he.trans_lt hh)
  exact ⟨hn,h1,he,hu hn ha ht⟩

end ChargeLimit.HardStep
