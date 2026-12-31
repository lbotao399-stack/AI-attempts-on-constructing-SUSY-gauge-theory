import SectorGap.QuarticSite
import SectorGap.QuarticCost

/-! # The correction in physical lattice units -/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered
namespace SectorGap.LocalOrder.Quartic

def singleScale (a : ℝ) : ℂ := (a ^ (-(3 : ℝ) / 2) : ℝ)

theorem pair_scale {a : ℝ} (ha : 0 < a) : singleScale a * singleScale a = scale a := by
  rw [singleScale,scale,← Complex.ofReal_mul,← Real.rpow_add ha]
  norm_num

variable {n : ℕ} [NeZero n] (x : Site n) {a : ℝ} (ha : 0 < a) (U : Config n)

theorem generator_at (p : Index) :
    polyAt a U x (FreeAlgebra.ι ℂ (factor p)) = singleScale a • gen x p := by
  rw [polyAt,FreeAlgebra.lift_ι_apply]
  simp [factor,Letter.weight,factorAt,bare,gen,singleScale]

include ha in
theorem two_at (p q : Index) :
    polyAt a U x (two p q) = scale a • (gen x p * gen x q) := by
  simp only [two,LatticeGap.word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,map_mul,generator_at,smul_mul_assoc,mul_smul_comm,← mul_smul,pair_scale ha]

include ha in
theorem four_at (p q r s : Index) :
    polyAt a U x (four p q r s) = (scale a * scale a) • product x p q r s := by
  have e : four p q r s = two p q * two r s := by
    simp [four,letters,two,LatticeGap.word,mul_assoc]
  rw [e,map_mul,two_at x ha,two_at x ha,smul_mul_assoc,mul_smul_comm,← mul_smul,
    mul_assoc,product]

include ha in
theorem mix_at (p q r s : Index) :
    polyAt a U x (mix p q r s) = scale a • lower x p q r s := by
  simp only [mix,lower,map_add,map_sub,map_smul,two_at x ha]
  module

include ha in
theorem physical (p q r s : Index) :
    order (polyAt a U x (adjust (scale a) (four p q r s))) =
      polyAt a U x (four p q r s) - (scale a * scale a * pf p q r s) • (1 : Obs n) := by
  rw [adjust_apply,on_four,map_add,map_smul,four_at x ha,mix_at x ha,← mul_smul,
    ← smul_add,map_smul,corrected,smul_sub,← mul_smul]

end SectorGap.LocalOrder.Quartic

#print axioms SectorGap.LocalOrder.Quartic.pair_scale
#print axioms SectorGap.LocalOrder.Quartic.generator_at
#print axioms SectorGap.LocalOrder.Quartic.two_at
#print axioms SectorGap.LocalOrder.Quartic.four_at
#print axioms SectorGap.LocalOrder.Quartic.mix_at
#print axioms SectorGap.LocalOrder.Quartic.physical
