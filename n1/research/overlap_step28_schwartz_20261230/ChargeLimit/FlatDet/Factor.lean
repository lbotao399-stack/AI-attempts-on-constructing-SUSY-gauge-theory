import ChargeLimit.FlatDet.Inverse

/-! The relative perturbation at positive mass factors through the massless propagator and a color diagonal multiplier of norm at most two. This includes both endpoints. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatDet

open Matrix
open Propagator (green flat Clean)
variable {n : Type} [Fintype n] [DecidableEq n] {A B E F U : Matrix n n ℂ}
  {x y t a b m : ℝ} {N : ℕ+} {cut : Paper.Lattice N} {V : GaugeField N}

def multiplier (cut : Paper.Lattice N) (m : ℝ) : FieldOp N := 1 - m • (base cut m)⁻¹

lemma multiplier_norm (cut : Paper.Lattice N) (hm : 0 ≤ m) (hl : m ≤ 1) :
    ‖multiplier cut m‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  exact (add_le_add le_rfl (mass_inverse cut trivial_regular hm hl)).trans_eq (by norm_num)

lemma multiplier_clean (cut : Paper.Lattice N) (hm : 0 ≤ m) (hl : m ≤ 1) :
    Clean (multiplier cut m) := by
  have ht := (clean_inverse (clean cut m) (base_unit cut hm hl)).scale ((-m:ℝ):ℂ)
  rw [Complex.coe_smul,neg_smul] at ht
  rw [multiplier,sub_eq_add_neg]
  exact Clean.one.add ht

lemma resolve (cut : Paper.Lattice N) (hm : 0 ≤ m) (hl : m ≤ 1) :
    green cut * multiplier cut m = (1-m) • (base cut m)⁻¹ := by
  have hx : base cut m = m • 1 + (1-m) • flat cut := rfl
  have he : (1-m) • (flat cut * (base cut m)⁻¹) = multiplier cut m := by
    have ht := Matrix.mul_nonsing_inv (base cut m) (base_unit cut hm hl)
    conv_lhs at ht =>
      lhs
      rw [hx]
    rw [Matrix.add_mul,smul_mul_assoc,Matrix.one_mul,smul_mul_assoc] at ht
    exact eq_sub_of_add_eq' ht
  rw [← he,mul_smul_comm,← Matrix.mul_assoc,Propagator.cancels,Matrix.one_mul]

end ChargeLimit.FlatDet
