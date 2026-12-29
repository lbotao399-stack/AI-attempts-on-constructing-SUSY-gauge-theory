import XuGap.Sprint01OrderRegistration

/-! # Second-trace projection and the boundary of a nonconstant mark -/
noncomputable section
namespace XuGap.Sprint01
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable {n : ℕ}

theorem unitMinus (i : Slot n) :
    unitRow i ᵥ* negChir n = if signAt i = 1 then 0 else unitRow i := by
  have hs : signAt i = 1 ∨ signAt i = -1 := by unfold signAt; split <;> simp
  have h : unitRow i ᵥ* ((1/2:ℂ) • ((1:Op n)+chir)) =
      (1/2:ℂ) • (unitRow i ᵥ* ((1:Op n)+chir)) := by
    rw [unitRow, Matrix.single_one_vecMul, Matrix.single_one_vecMul]
    rfl
  rw [negChir, Matrix.vecMul_sub, Matrix.vecMul_one, posChir, upper, h,
    Matrix.vecMul_add, Matrix.vecMul_one, unit_chir, signSpin]
  rcases hs with h | h <;> simp [h]
  module

theorem minusExpansion (f : Test (Slot n)) :
    slotX n (f ᵥ* negChir n) =
      ∑ i : Slot n, f i • slotX n (unitRow i ᵥ* negChir n) := by
  exact (coordinateSum ((slotX n).comp (negChir n).vecMulLinear) f).symm

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (ha : gaugeDensity r.beta U ≠ 0) (hν : (4:ℤ) ∣ indexValue r U)
include ha hν

theorem markedMinus (w : r.slots) (hw : signAt w = -1) (f : Test r.slots) :
    let L := fockForm (reference r.geometry.n)
    let X := slotX r.geometry.n
    let V := sourceKet r U true
    L (X (unitRow w) (X (f ᵥ* negChir r.geometry.n) V)) =
      L (X (unitRow w) (X f V)) := by
  dsimp only
  rw [minusExpansion, ← coordinateSum (slotX r.geometry.n) f]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [unitMinus]
  split
  next hi =>
    have h := markedVanish r U ha hν [w,i] (by simp [degree, hw, hi])
    rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
    exact congrArg (fun u => f i * u) h.symm
  next => rfl

/-- Super (9b) after selecting the minus slot at fixed plus output.
The last term is the actual distant row, including its vacuum factor. -/
theorem secondTraceE1 (w : r.slots) (hw : signAt w = -1) (f : Test r.slots) :
    let g := f ᵥ* posChir r.geometry.n
    let L := fockForm (reference r.geometry.n)
    let X := slotX r.geometry.n
    let probe := X (unitRow w)
    2 * L (probe (X ((g ᵥ* overlap U) ᵥ* negChir r.geometry.n) (sourceKet r U true))) =
    -2 * L (probe (X g (original U))) +
      2 * ((g ᵥ* ((1-overlap U)*charge)) ⬝ᵥ unitRow w) * L (original U) := by
  dsimp only
  rw [markedMinus r U ha hν w hw]
  exact markedE1 r U ha hν _ _

omit ha hν in
theorem siteSeparation (w i : Slot n) (hw : w.1 ≠ i.1) : charge w i = 0 := by
  simp [charge, liftSpin, hw]

omit ha hν in
theorem profileDifference (d fᵢ fⱼ : ℂ) :
    (-d*fⱼ) - (-(fᵢ*d+d*fⱼ)/2) = (fᵢ-fⱼ)*d/2 := by ring

omit ha hν in
theorem uniformBoundary {I : Type} [Fintype I] [DecidableEq I]
    (D : Matrix I I ℂ) (m : ℂ) :
    D * ((1-m) • (1 : Matrix I I ℂ)) + m • (1 : Matrix I I ℂ) =
      m • (1 : Matrix I I ℂ) + (1-m) • D := by
  rw [Algebra.mul_smul_comm, mul_one, add_comm]

/- Entry (0,2) of the mixed Words block and F=diag(I₂,0₂). -/
omit ha hν in
theorem localBoundary :
    let d := Fixed.c * Fixed.s
    (-d*0) - (-(1*d+d*0)/2) = (6:ℂ)/25 ∧ (6:ℂ)/25 ≠ 0 := by
  norm_num [Fixed.c, Fixed.s]

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.unitMinus
#print axioms XuGap.Sprint01.minusExpansion
#print axioms XuGap.Sprint01.markedMinus
#print axioms XuGap.Sprint01.secondTraceE1
#print axioms XuGap.Sprint01.siteSeparation
#print axioms XuGap.Sprint01.profileDifference
#print axioms XuGap.Sprint01.uniformBoundary
#print axioms XuGap.Sprint01.localBoundary
