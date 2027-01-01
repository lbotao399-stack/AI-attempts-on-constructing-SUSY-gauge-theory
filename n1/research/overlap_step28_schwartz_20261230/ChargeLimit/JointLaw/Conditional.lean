import ChargeLimit.JointLaw.Budget

/-! The same thermal Haar resources suffice for every conditional test, in all six face directions. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}

theorem conditional (hc : IsCutoff c) (ha : 0 ≤ A) : Nonempty (Budget c A) := by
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
  intro N β r hn hb hr hu p W hw hw' hi y
  obtain ⟨ht,hl⟩ := max_le_iff.mp hb
  have ht' := H.large.trans ht
  have hβ := zero_lt_one.trans_le ht'
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := Bulk.radius hd ht' hl
  have hsr : s = r := by
    have hh := mul_left_cancel₀ hβ.ne' (h₁.trans hu.symm)
    nlinarith
  subst s
  have hn' : 0 ≤ A*r^3 := by positivity
  have hi' : (∫ _ : SU2, A*r^3 ∂haar) ≤ A*r^3 := by
    rw [integral_const,probReal_univ,one_smul]
  refine local_bound K hn ht' (by positivity) hw hw' hn' hi y ?_
  exact Plaquettes.comparison K H ht hr h₃ he
    (Plaquettes.numerator_le K hr hc₁ (hg β r hβ hr hu h₂) (fun _ => hn') hi' ha N)

end ChargeLimit.JointLaw
