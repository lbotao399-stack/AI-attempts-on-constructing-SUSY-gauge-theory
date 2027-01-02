import Su2Joint.Centered

/-! Move an uncontracted row through any already selected noise rows. Its parity is kept until taking the norm. -/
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
variable {I J : Type}

def selectedNoise (J : Type) {k : ℕ} (f : Fin k → Test (Slot n)) :=
  ExteriorAlgebra.map (center n J) (blade f)

theorem prefix_empty (J : Type) (f : Fin 0 → Test (Slot n)) : selectedNoise J f = 1 := by
  rw [selectedNoise,blade_nil,map_one]

theorem prefix_last {k : ℕ} (f : Fin k → Test (Slot n)) (z : Test (Slot n)) :
    selectedNoise J (Fin.snoc f z) = selectedNoise J f * ι _ (center n J z) := by
  rw [selectedNoise,selectedNoise,blade_snoc,map_mul,gen]
  exact congrArg (_ * ·) (ExteriorAlgebra.map_apply_ι _ _)

theorem prefix_exchange {k : ℕ} (f : Fin k → Test (Slot n)) (u : Test J) :
    selectedNoise J f * ι _ (keep n J u) = ((-1:ℂ)^k) • (ι _ (keep n J u) * selectedNoise J f) := by
  induction k with
  | zero => rw [prefix_empty,one_mul,mul_one,pow_zero,one_smul]
  | succ k ih =>
    rw [show selectedNoise J f = ι _ (center n J (f 0)) * selectedNoise J (fun i : Fin k => f i.succ) by
      rw [selectedNoise,blade_head,map_mul,gen,selectedNoise]
      exact congrArg (· * _) (ExteriorAlgebra.map_apply_ι _ _)]
    have hs : ι (0:QuadraticForm ℂ (Split n J)) (center n J (f 0)) * ι _ (keep n J u) =
        -(ι _ (keep n J u) * ι _ (center n J (f 0))) :=
      eq_neg_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [mul_assoc,ih,mul_smul_comm,← mul_assoc,hs,neg_mul,mul_assoc,pow_succ,
      mul_neg_one,neg_smul,smul_neg]

theorem keep_prefix {k : ℕ} (f : Fin k → Test (Slot n)) (u : Test J) (p : Polynomial n J) :
    expectation n J (selectedNoise J f * (ι _ (keep n J u) * p)) =
      ((-1:ℂ)^k) • (gen u * expectation n J (selectedNoise J f * p)) := by
  rw [← mul_assoc,prefix_exchange,smul_mul_assoc,mul_assoc,map_smul,keep_step]

theorem split_cost (s : Size J) {k : ℕ} (f : Fin k → Test (Slot n)) (w : Split n J)
    (p : Polynomial n J) :
    exterior s (expectation n J (selectedNoise J f * (ι _ w * p))) ≤
      exterior s (expectation n J (selectedNoise J (Fin.snoc f w.1) * p)) +
      s.cost w.2 * exterior s (expectation n J (selectedNoise J f * p)) := by
  have he : ι (0:QuadraticForm ℂ (Split n J)) w =
      ι _ (center n J w.1) + ι _ (keep n J w.2) := by
    rw [← map_add]
    simp [center,keep]
  rw [he,add_mul,mul_add,map_add,← mul_assoc (selectedNoise J f) (ι _ (center n J w.1)),
    ← prefix_last,keep_prefix]
  apply (exterior_add _ _ _).trans
  apply add_le_add le_rfl
  rw [exterior_scale,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact (exterior_mul _ _ _).trans
    (mul_le_mul_of_nonneg_right (exterior_gen s _) (nonnegative _ _))

end XuGap.Su2Construction.Joint
end
