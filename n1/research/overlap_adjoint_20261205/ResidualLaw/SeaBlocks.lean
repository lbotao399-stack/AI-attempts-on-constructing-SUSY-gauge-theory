import ResidualLaw.SeaDeletion

/-! The raw inverse and its centered counterpart obey the same
unit-constant height bound. In the raw channel this keeps the exact
interference with the contact. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2GWAlgebra
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable (h : gaugeDensity β U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
open scoped ComplexConjugate

def sea_block (t s : ℝ) (mark : Bool) : Op n :=
  atom U s * sea_kernel U t mark

def sea_entry (t s : ℝ) (mark : Bool) (x y : Test (Slot n)) : ℂ :=
  (x ᵥ* sea_block U t s mark) ⬝ᵥ y

include h hm hm1 in
theorem sea_block_split (s : ℝ) (mark : Bool) :
    sea_block U m s mark =
      ((1-m:ℝ):ℂ) • (atom U s * sea_K U m * (-charge)) +
        if mark then contactAtom U s else 0 := by
  cases mark <;> simp only [sea_block,sea_kernel,sea_contact β U h hm hm1,sea_covariance,
    contactAtom,Bool.false_eq_true,if_true,if_false,mul_add,mul_smul_comm,← mul_assoc,add_zero]
  exact add_comm _ _

include h hm hm1 in
theorem sea_entry_split (s : ℝ) (mark : Bool) (x y : Test (Slot n)) :
    sea_entry U m s mark x y =
      ((1-m:ℝ):ℂ) * sea_at U m s x y + if mark then contactAt U s x y else 0 := by
  rw [sea_entry,sea_block_split β U h hm hm1,Matrix.vecMul_add,row_scale_right,
    add_dotProduct,smul_dotProduct,smul_eq_mul]
  cases mark <;> simp only [Bool.false_eq_true,if_true,if_false,Matrix.vecMul_zero,
    zero_dotProduct,sea_at,contactAt]

include h hm hm1 in
theorem sea_block_skew (s : ℝ) (mark : Bool) :
    (sea_block U m s mark)ᵀ = -sea_block U m s mark := by
  rw [sea_block_split β U h hm hm1]
  cases mark <;> simp only [Bool.false_eq_true,if_true,if_false,add_zero,
    Matrix.transpose_add,Matrix.transpose_smul,sea_at_skew β U h hm hm1 s,
    contact_skew h s,smul_neg,neg_add]

include h hm hm1 in
theorem sea_raw_power {s : ℝ} (hs : 0 ≤ s) :
    (sea_raw U m * star (sea_raw U m)) * atom U s =
      (((s + m^2*(1-s))⁻¹:ℝ):ℂ) • atom U s := by
  have ha : (star (massive U m) * massive U m) * atom U s =
      ((s + m^2*(1-s):ℝ):ℂ) • atom U s := by
    rw [sea_normal β U h,singular_left h,add_mul,smul_mul_assoc,sub_mul,one_mul,
      (atom_fibre h s).right,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_sub,Complex.ofReal_one]
    module
  have h1 := (sea_inverse_pair β U h hm hm1).1
  have h2 : star ((massive U m)⁻¹) * star (massive U m) = 1 := by
    rw [← star_mul,(sea_inverse_pair β U h hm hm1).2,star_one]
  have e := congrArg (fun X => ((massive U m)⁻¹ * star ((massive U m)⁻¹)) * X) ha
  dsimp only at e
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (star ((massive U m)⁻¹)),h2,mul_one,h1,
    one_mul,mul_smul_comm] at e
  obtain ⟨hp,hq⟩ := sea_height_lower hm hm1 hs
  have hn := Complex.ofReal_ne_zero.mpr (hp.trans_le hq).ne'
  rw [sea_raw,charge_gram,Complex.ofReal_inv]
  exact (inv_smul_eq_iff₀ hn).mpr e |>.symm

include h hm hm1 in
theorem sea_block_power {s : ℝ} (hs : 0 ≤ s) (mark : Bool) :
    sea_block U m s mark * star (sea_block U m s mark) =
      ((((if mark then 1 else (1-m)^2 * (1-s)) / (s + m^2*(1-s)) : ℝ)):ℂ) • atom U s := by
  rw [sea_block,star_mul,atom_adjoint h,mul_assoc,← mul_assoc (sea_kernel U m mark)]
  cases mark
  · simp only [sea_kernel,Bool.false_eq_true,if_false,star_smul,Complex.star_def,Complex.conj_ofReal,
      smul_mul_assoc,mul_smul_comm,sea_covariance,charge_gram,← sea_K_normal β U h hm hm1,
      sea_project_gram β U h hm hm1 hs,(atom_fibre h s).sq,smul_smul]
    rw [mul_div_assoc,Complex.ofReal_mul,Complex.ofReal_pow,pow_two ((↑(1-m:ℝ)):ℂ),mul_assoc]
  · simp only [sea_kernel,if_true,sea_raw_power β U h hm hm1 hs,one_div,mul_smul_comm,
      (atom_fibre h s).sq]

#print axioms XuGap.sea_block
#print axioms XuGap.sea_entry
#print axioms XuGap.sea_block_split
#print axioms XuGap.sea_entry_split
#print axioms XuGap.sea_block_skew
#print axioms XuGap.sea_raw_power
#print axioms XuGap.sea_block_power
end XuGap
