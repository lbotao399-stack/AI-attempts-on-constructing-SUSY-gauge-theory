import ChargeLimit.Bulk.Small

/-! Remove the field-independent plaquette energy, keeping the exact cutoff on every face. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open LocalHaar (Space put)
open TreeHaar (Free fill)
open Force (chord faces)
open Fluctuation (pf)
variable {N : ℕ+} {β r s t a b d k u l : ℝ} {c : SU2 → ℝ} {V : GaugeField N}
  {U : GaugeField (N*2)} {F : Links (Free N)} {A : Tree.Links N} {W : LocalHaar.Window}

def fieldFactor (N : ℕ+) (β : ℝ) := Real.exp (β * (faces N).card)
def atom (β : ℝ) (c : SU2 → ℝ) (g : SU2) := Real.exp (-β * Force.energy g) * c g

lemma factor_pos (N : ℕ+) (β : ℝ) : 0 < fieldFactor N β := Real.exp_pos _

lemma atom_nn (hc : IsCutoff c) (β : ℝ) (g : SU2) : 0 ≤ atom β c g :=
  mul_nonneg (Real.exp_pos _).le (hc.nonneg _)

lemma product (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    wilsonWeight β c U =
      fieldFactor N β * ∏ p ∈ faces N, atom β c (Force.loop p U) := by
  rw [Laplace.weight_eq β hc,fieldFactor]
  simp only [atom,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]
  rw [← mul_assoc,← Real.exp_add,Force.action]
  congr 2
  ring

lemma atom_lower (hb : 0 ≤ β) (hr : β * r^2 ≤ 1)
    (hc : ∀ g : SU2, chord g ≤ 4*r → l ≤ c g) (hl : 0 < l) {g : SU2}
    (hg : chord g ≤ 4*r) : Real.exp (-8)*l ≤ atom β c g := by
  have hs := pow_le_pow_left₀ (Forest.su.nonneg _) hg 2
  have hu : Force.energy g ≤ 8 * r^2 := by nlinarith only [hs,Force.energy_eq g]
  have hh := mul_le_mul_of_nonneg_left hu hb
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hh,hr]))
    (hc g hg) hl.le (Real.exp_pos _).le

lemma weight_lower (hw : IsCutoff c) (hb : 0 ≤ β) (hr : β * r^2 ≤ 1)
    (hc : ∀ g : SU2, chord g ≤ 4*r → l ≤ c g) (hl : 0 < l)
    (hu : ∀ e, chord (U e) ≤ r) :
    fieldFactor N β * ((Real.exp (-8)*l)^96)^count N ≤ wilsonWeight β c U := by
  rw [product β hw,← pow_mul,← face_count,← Finset.prod_const]
  refine mul_le_mul_of_nonneg_left ?_ (factor_pos _ _).le
  exact Finset.prod_le_prod (fun _ _ => by positivity)
    (fun p _ => atom_lower hb hr hc hl (small_loop hu p))

end ChargeLimit.Bulk
