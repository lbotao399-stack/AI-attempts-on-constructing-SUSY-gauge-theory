import Su2Joint.Charts

/-! The normalized auxiliary reference is the ordered plus Gaussian at precision two. Its normal-ordered moments and the derivative rule hold also on odd polynomials. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra

def reference (n : ℕ) : Ket (Slot n) :=
  (Block.empty n).toLinearMap.comp (wick n (-(1/2))).toLinearMap

theorem reference_ordered [NeZero n] (e : Even n) (p : Bra (Slot n)) :
    reference n p = (2:ℂ)⁻¹^(6*n^4) * gaussian n 2 p := by
  have h := gaussian_wick e (s:=2) (by norm_num) p
  rw [Complex.ofReal_ofNat] at h
  change Block.empty n (wick n (-(1/2)) p) = _
  simpa only [one_div] using h.symm

theorem reference_wick (p : Bra (Slot n)) : reference n (wick n (1/2) p) = Block.empty n p := by
  change Block.empty n (wick n (-(1/2)) (wick n (1/2) p)) = _
  rw [wick_cancel]

theorem reference_unit (n : ℕ) : reference n 1 = 1 := by
  simpa only [wick_one,map_one] using reference_wick (1:Bra (Slot n))

theorem reference_step (u : Test (Slot n)) (p : Bra (Slot n)) :
    reference n (gen u * p) = (1/2:ℂ) * reference n (contractLeft (contactForm n u) p) := by
  change Block.empty n (wick n (-(1/2)) (gen u * p)) = _
  rw [wick_step,map_sub,map_mul,empty_letter,zero_mul,map_smul,smul_eq_mul,neg_mul,zero_sub,neg_neg]
  rfl

theorem reference_pair (u v : Test (Slot n)) :
    reference n (gen u * gen v) = (1/2:ℂ) * contactForm n u v := by
  change Block.empty n (wick n (-(1/2)) (gen u * gen v)) = _
  rw [wick_pair,map_sub,map_mul,empty_letter,zero_mul,map_smul,map_one,smul_eq_mul,mul_one,
    neg_mul,zero_sub,neg_neg]

theorem empty_map (T : Test (Slot n) →ₗ[ℂ] Test (Slot l)) (p : Bra (Slot n)) :
    Block.empty l (ExteriorAlgebra.map T p) = Block.empty n p := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  | ι_mul a v _ =>
    rw [map_mul (ExteriorAlgebra.map T),
      show ExteriorAlgebra.map T (ι _ v) = gen (T v) from ExteriorAlgebra.map_apply_ι _ _,
      map_mul,empty_letter,zero_mul,map_mul,show Block.empty n (ι _ v) = 0 from empty_letter _,
      zero_mul]

theorem stationary (U : Config (n*3)) (p : Bra (Slot n)) :
    reference (n*3) (pull (mean U) (1/3) p) = reference n p := by
  obtain ⟨p,rfl⟩ := (wick n (1/2)).surjective p
  rw [forward_chart,reference_wick,reference_wick,empty_map]

theorem reverse_stationary (U : Config (n*3)) (p : Bra (Slot (n*3))) :
    reference n (conditional U p) = reference (n*3) p := by
  obtain ⟨p,rfl⟩ := (wick (n*3) (1/2)).surjective p
  rw [conditional_chart,reference_wick,reference_wick,empty_map]

end XuGap.Su2Construction.Joint
end
