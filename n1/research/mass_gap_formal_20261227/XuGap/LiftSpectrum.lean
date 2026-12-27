import XuGap.LiftUniform

/-!
# Both translation generators on the actual output intervals and the fixed input
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : H →L[ℂ] H} {Ω : H} {Y : ℕ → H →L[ℂ] H} {m : ℕ} {C : ℝ}

/-- The first piece includes energy one. Subsequent pieces are
(j,j+1]. The two signs of the bounded flow act on opposite sides. -/
structure LiftCuts (V : H →L[ℂ] H) (Ω : H) where
  piece : ℕ → H →L[ℂ] H
  initial : piece 0 = V
  norm : ∀ j, ‖piece j‖ ≤ 1
  idem : V * V = V
  hermitian : IsSelfAdjoint V
  orth : ∀ j, j ≠ 0 → V * piece j = 0
  vacuum : V Ω = Ω
  generator : ℕ → H →L[ℂ] H
  unit : ∀ j, UnitInterval (generator j) j
  U : ℕ → ℝ → H →L[ℂ] H
  start : ∀ j, U j 0 = 1
  contract : ∀ j t, ‖U j t‖ ≤ 1
  reduce : ∀ j t, Commute V (U j t)
  positive : ∀ j t, HasDerivAt (U j) ((Complex.I • generator j) * U j t) t
  negative : ∀ t, HasDerivAt (fun s => U 0 (-s)) (U 0 (-t) * (-Complex.I • generator 0)) t
  commute : ∀ t, Commute (generator 0) (U 0 t)
  fixed : ∀ t, U 0 t Ω = Ω

structure LiftGrowth (V : H →L[ℂ] H) (Y : ℕ → H →L[ℂ] H) (m : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  low : V * Y 0 * V = Y 0
  poly : ∀ j, ‖Y j‖ ≤ C * (1+(j:ℝ))^m

omit [CompleteSpace H] in
theorem transfer_interval {A B : H →L[ℂ] H} {j : ℕ}
    (ha : UnitInterval A j) (hb : UnitInterval B 0) :
    inTransferBand (timeAction 1 A B) j := by
  let A' := A - (↑((j:ℝ)+1/2):ℂ) • (1 : H →L[ℂ] H)
  let B' := B - (↑((0:ℝ)+1/2):ℂ) • (1 : H →L[ℂ] H)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h :
      (timeAction 1 A B - (j * Complex.I) • (1 : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))) x =
        Complex.I • (A' * x - x * B') := by
    change (Complex.I * (↑(1:ℝ):ℂ)) • (A*x-x*B) - (j * Complex.I) • x = _
    unfold A' B'
    rw [Complex.ofReal_one,mul_one,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one,mul_comm (j:ℂ),← smul_smul,← smul_sub,
      show (↑((j:ℝ)+1/2):ℂ) = (j:ℂ)+(↑((0:ℝ)+1/2):ℂ) by push_cast; ring,add_smul]
    congr 1
    abel
  rw [h,norm_smul Complex.I (A'*x-x*B'),Complex.norm_I,one_mul,one_mul]
  have h₁ : ‖A'*x‖ ≤ 1/2 * ‖x‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h₂ : ‖x*B'‖ ≤ ‖x‖ * (1/2) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  linarith [norm_sub_le (A'*x) (x*B')]

variable (p : LiftCuts V Ω)

include p in
theorem LiftCuts.contract_low : ‖V‖ ≤ 1 := by
  rw [← p.initial]
  exact p.norm 0

def LiftCuts.block (Y : ℕ → H →L[ℂ] H) (j : ℕ) (t : ℝ) :=
  p.U j t * (p.piece j * Y j * V) * p.U 0 (-t)

theorem LiftCuts.derivative (Y : ℕ → H →L[ℂ] H) (j : ℕ) (t : ℝ) :
    HasDerivAt (p.block Y j)
      (timeAction 1 (p.generator j) (p.generator 0) (p.block Y j t)) t := by
  have h := ((p.positive j t).mul_const (p.piece j * Y j * V)).mul (p.negative t)
  unfold block
  convert h using 1
  change (Complex.I * (↑(1:ℝ):ℂ)) • (p.generator j * p.block Y j t - p.block Y j t * p.generator 0) = _
  simp only [block,Complex.ofReal_one,mul_one,smul_mul_assoc,mul_smul_comm,mul_assoc,
    smul_sub,neg_smul,mul_neg,smul_add,smul_neg,sub_eq_add_neg]

#print axioms XuGap.transfer_interval
#print axioms XuGap.LiftCuts.contract_low
#print axioms XuGap.LiftCuts.derivative

end XuGap
