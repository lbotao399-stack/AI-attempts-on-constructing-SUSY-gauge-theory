import ChargeLimit.Plaquettes.Local

/-! Variational bound on each plaquette law. Its cost is uniform for every continuous nonnegative probe in a fixed thermal Haar budget. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}

structure Bound (c : SU2 → ℝ) (A : ℝ) where
  threshold : ℝ
  large : 1 ≤ threshold
  value : ℝ
  pos : 0 < value
  log_test : ∀ {N : ℕ+} {β r : ℝ}, 2 ≤ N.val → threshold ≤ β → 0 < r → β*r^2 = 1 →
    ∀ {w : SU2 → ℝ}, Continuous w → (∀ g, 0 ≤ w g) → (∫ g, w g ∂haar) ≤ A*r^3 →
    ∀ (b : Bool) (a : Paper.Lattice (N*2)) {i j : Fin 4}, i ≠ j →
      mean β c (probe w b a i j) ≤ value + 12 * Real.log β / count N

theorem entropy (hc : IsCutoff c) (ha : 0 ≤ A) : Nonempty (Bound c A) := by
  obtain ⟨K⟩ := Force.collar hc
  obtain ⟨H⟩ := Bulk.pressure hc
  obtain ⟨d,C,hd,hc₁,hg⟩ := Bulk.gaussian_bound
  let B := K.C^96*(C+A)^48
  have hp := H.pos
  have hk := K.pos
  have hC := zero_lt_one.trans_le hc₁
  have he : 0 < B := by unfold B; positivity
  refine ⟨⟨max H.threshold ((d⁻¹)^2),H.large.trans (le_max_left _ _),
    2*(|Real.log B|+H.K),by positivity,?_⟩⟩
  intro N β r hn hb hr hu w hw hw' hi b a i j hij
  obtain ⟨ht,hl⟩ := max_le_iff.mp hb
  have ht' := H.large.trans ht
  have hβ := zero_lt_one.trans_le ht'
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := Bulk.radius hd ht' hl
  have hsr : s = r := by
    have hh := mul_left_cancel₀ hβ.ne' (h₁.trans hu.symm)
    nlinarith
  subst s
  refine local_bound K hn ht' (by positivity) hw hw' b a hij ?_
  exact comparison K H ht hr h₃ he
    (numerator_le K hr hc₁ (hg β r hβ hr hu h₂) hw' hi ha N)

end ChargeLimit.Plaquettes
