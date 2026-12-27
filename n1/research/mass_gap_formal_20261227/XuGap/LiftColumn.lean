import XuGap.LiftSpectrum

/-!
# Projected input, untruncated output and adjoint vacuum columns
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : H →L[ℂ] H} {Ω : H} {Y : ℕ → H →L[ℂ] H} {m : ℕ} {C : ℝ}
variable (p : LiftCuts V Ω) (h : LiftGrowth V Y m C)

theorem LiftCuts.bound (Y : ℕ → H →L[ℂ] H) (j : ℕ) (t : ℝ) :
    ‖p.block Y j t‖ ≤ ‖Y j‖ := by
  unfold block
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (p.contract 0 _)).trans
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (p.contract j _)).trans
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p.contract_low).trans
        ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (p.norm j))))))))

theorem LiftCuts.vacuum_bound (Y : ℕ → H →L[ℂ] H) (j : ℕ) (t : ℝ) :
    ‖p.block Y j t Ω‖ ≤ ‖Y j Ω‖ := by
  simp only [block,ContinuousLinearMap.mul_apply,p.fixed,p.vacuum]
  exact ((p.U j t).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (p.contract j t)).trans
      (((p.piece j).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (p.norm j))))

def LiftCuts.transfer (h : LiftGrowth V Y m C) : LowerTransfer (H →L[ℂ] H) m C where
  nonneg := h.nonneg
  flow j := timeAction 1 (p.generator j) (p.generator 0)
  band j := transfer_interval (p.unit j) (by simpa using p.unit 0)
  block := p.block Y
  point j t := (p.bound Y j t).trans (h.poly j)
  derivative := p.derivative Y

theorem LiftGrowth.starred (h : LiftGrowth V Y m C) (hv : IsSelfAdjoint V) :
    LiftGrowth V (fun j => star (Y j)) m C := by
  refine ⟨h.nonneg,?_,fun j => (norm_star (Y j)).trans_le (h.poly j)⟩
  simpa only [star_mul,show star V = V from hv,mul_assoc] using congrArg star h.low

def LiftCuts.column (h : LiftGrowth V Y m C) (f : TimeTest) := (p.transfer h).translate f 0

theorem LiftCuts.term (h : LiftGrowth V Y m C) (f : TimeTest) (j : ℕ) :
    (p.transfer h).part f j 0 = ∫ t, f t • p.block Y j t := by
  simp only [LowerTransfer.part,transfer,add_zero]

theorem LiftCuts.integrable (h : LiftGrowth V Y m C) (f : TimeTest) (j : ℕ) :
    Integrable (fun t => f t • p.block Y j t) := by
  simpa only [transfer,add_zero] using (p.transfer h).integrable f j 0

theorem LiftCuts.zero_high (h : LiftGrowth V Y m C) (f : TimeTest) (j : ℕ) (hj : j ≠ 0) :
    V * (p.transfer h).part f j 0 = 0 := by
  rw [p.term h]
  let L := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) V
  have e (t : ℝ) : L (p.block Y j t) = 0 := by
    change V * p.block Y j t = 0
    rw [block,← mul_assoc,← mul_assoc,(p.reduce j t).eq,mul_assoc _ V,← mul_assoc V,
      ← mul_assoc V,p.orth j hj,zero_mul,zero_mul,mul_zero,zero_mul]
  change L _ = _
  rw [← L.integral_comp_comm (p.integrable h f j)]
  simp_rw [map_smul,e,smul_zero]
  simp

#print axioms XuGap.LiftCuts.bound
#print axioms XuGap.LiftCuts.vacuum_bound
#print axioms XuGap.LiftGrowth.starred
#print axioms XuGap.LiftCuts.term
#print axioms XuGap.LiftCuts.integrable
#print axioms XuGap.LiftCuts.zero_high

end XuGap
