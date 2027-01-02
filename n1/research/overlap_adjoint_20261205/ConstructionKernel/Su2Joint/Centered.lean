import Su2Joint.Noise

/-! Mass-one moments on every blade of the noise subspace. The Gram estimate removes a potential factorial loss in the contraction operator. -/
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
variable (J : Type)

theorem center_unwick (p : Bra (Slot n)) :
    expectation n J (ExteriorAlgebra.map (center n J) (wick n 1 p)) =
      (Block.empty n p) • (1 : Bra J) := by
  let A := ExteriorAlgebra.map (center n J)
  change expectation n J (A (wick n 1 p)) = _
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,wick_one,show A (z • (1:Bra (Slot n))) = z • A 1 from A.toLinearMap.map_smul z 1,map_one,map_smul,expect_one,
      map_smul,map_one,smul_eq_mul,mul_one]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,map_add,add_smul]
  | ι_mul a u _ =>
    change expectation n J (A (wick n 1 (gen u * a))) = Block.empty n (gen u * a) • _
    rw [wick_left,one_smul,map_sub A,map_mul A,map_sub,
      show A (gen u) = ι _ (center n J u) from ExteriorAlgebra.map_apply_ι _ _,
      expect_step,show gen (center n J u).2 = 0 from map_zero (ExteriorAlgebra.ι ℂ),
      zero_mul,zero_add,map_mul,empty_letter,zero_mul,zero_smul]
    exact sub_eq_zero.mpr (congrArg (expectation n J) (center_delete u _))

theorem center_expect (p : Bra (Slot n)) :
    expectation n J (ExteriorAlgebra.map (center n J) p) =
      (Block.empty n (wick n (-1) p)) • (1 : Bra J) := by
  have h := center_unwick J (wick n (-1) p)
  have e := wick_cancel (-1) p
  rw [neg_neg] at e
  rw [e] at h
  exact h

theorem center_word [NeZero n] (e : Even n) {k : ℕ} (f : Fin k → Test (Slot n)) :
    ‖Block.empty n (wick n (-1) (blade f))‖ ≤ ∏ i, len (f i) := by
  have ha : gaugeDensity 0 (1:Config n) ≠ 0 := (ActualU2GaugeMass.identity_gauge_positive 0).ne'
  have hw := gaussian_wick e (s:=1) zero_lt_one (blade f)
  rw [Complex.ofReal_one,inv_one,one_pow,one_mul,gaussian_read,Complex.ofReal_one,one_smul,
    ← unit_mass_matrix (1:Config n)] at hw
  rw [← hw]
  exact WardGram.absolute 0 1 1 f e ha zero_le_one le_rfl

theorem center_cost [NeZero n] (e : Even n) (s : Size J) {k : ℕ} (f : Fin k → Test (Slot n)) :
    exterior s (expectation n J (ExteriorAlgebra.map (center n J) (blade f))) ≤
      ∏ i, len (f i) := by
  rw [center_expect,exterior_scale]
  exact (mul_le_mul (center_word e f) (exterior_one _) (nonnegative _ _)
    (Finset.prod_nonneg fun _ _ => len_nonneg _)).trans_eq (mul_one _)

end XuGap.Su2Construction.Joint
end
