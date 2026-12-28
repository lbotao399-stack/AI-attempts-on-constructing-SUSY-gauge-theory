import XuGap.PauliAlgebra

/-!
# Spin matrices, chirality and the antiunitary intertwiner

The chirality index comes before the within-chirality index.
-/

noncomputable section
open Matrix Complex
open scoped Kronecker
namespace XuGap

def boxGamma : Fin 4 → CBlock ChiralPair :=
  Fin.lastCases (motive := fun _ : Fin 4 => CBlock ChiralPair)
    (sigmaX ⊗ₖ (1 : CBlock (Fin 2))) (fun a => sigmaY ⊗ₖ pauliSpin a)

def boxChir : CBlock ChiralPair := sigmaZ ⊗ₖ (1 : CBlock (Fin 2))

def boxJ : CBlock ChiralPair := (1 : CBlock (Fin 2)) ⊗ₖ skewTwo

theorem boxGamma_last : boxGamma (Fin.last 3) = sigmaX ⊗ₖ (1 : CBlock (Fin 2)) := by
  rw [boxGamma, Fin.lastCases_last]

theorem boxGamma_first (a : Fin 3) : boxGamma a.castSucc = sigmaY ⊗ₖ pauliSpin a := by
  rw [boxGamma, Fin.lastCases_castSucc]

theorem boxGamma_star (i : Fin 4) : star (boxGamma i) = boxGamma i := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · rw [boxGamma_last, tensorStar, star_one, show star sigmaX = sigmaX from pauliStar 0]
  · rw [boxGamma_first, tensorStar, show star sigmaY = sigmaY from pauliStar 1, pauliStar]

theorem boxGamma_square (i : Fin 4) : boxGamma i * boxGamma i = 1 := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · rw [boxGamma_last, ← mul_kronecker_mul, one_mul, show sigmaX * sigmaX = 1 from pauliSquare 0,
      one_kronecker_one]
  · rw [boxGamma_first, ← mul_kronecker_mul, pauliSquare,
      show sigmaY * sigmaY = 1 from pauliSquare 1, one_kronecker_one]

theorem boxGamma_swap (i j : Fin 4) (h : i ≠ j) :
    boxGamma i * boxGamma j = -(boxGamma j * boxGamma i) := by
  have hxy : sigmaX * sigmaY = -(sigmaY * sigmaX) := pauliSwap 0 1 (by decide)
  revert h
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · exact fun h => (h rfl).elim
    · intro _
      rw [boxGamma_last, boxGamma_first, ← mul_kronecker_mul, ← mul_kronecker_mul,
        hxy, one_mul, mul_one, tensorNegLeft]
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · intro _
      rw [boxGamma_first, boxGamma_last, ← mul_kronecker_mul, ← mul_kronecker_mul,
        hxy, mul_one, one_mul, tensorNegLeft, neg_neg]
    · intro h
      have hab : a ≠ b := fun he => h (congrArg Fin.castSucc he)
      rw [boxGamma_first, boxGamma_first, ← mul_kronecker_mul, ← mul_kronecker_mul,
        pauliSwap _ _ hab, tensorNegRight]

theorem boxChir_star : star boxChir = boxChir := by
  rw [boxChir, tensorStar, show star sigmaZ = sigmaZ from pauliStar 2, star_one]

theorem boxChir_square : boxChir * boxChir = 1 := by
  rw [boxChir, ← mul_kronecker_mul, show sigmaZ * sigmaZ = 1 from pauliSquare 2, one_mul,
    one_kronecker_one]

theorem boxChir_odd (i : Fin 4) : boxChir * boxGamma i = -(boxGamma i * boxChir) := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · rw [boxChir, boxGamma_last, ← mul_kronecker_mul, ← mul_kronecker_mul,
      show sigmaZ * sigmaX = -(sigmaX * sigmaZ) from pauliSwap 2 0 (by decide), tensorNegLeft]
  · rw [boxChir, boxGamma_first, ← mul_kronecker_mul, ← mul_kronecker_mul,
      show sigmaZ * sigmaY = -(sigmaY * sigmaZ) from pauliSwap 2 1 (by decide),
      tensorNegLeft, one_mul, mul_one]

theorem boxJ_star : star boxJ = -boxJ := by
  rw [boxJ, tensorStar, star_one, skewTwoStar, tensorNegRight]

theorem boxJ_bar : barBlock boxJ = boxJ := by
  rw [boxJ, tensorBar, barBlock_one, skewTwoBar]

theorem boxJ_square : boxJ * boxJ = -1 := by
  rw [boxJ, ← mul_kronecker_mul, one_mul, skewTwoSquare, tensorNegRight, one_kronecker_one]

theorem boxJ_chir : boxJ * barBlock boxChir = boxChir * boxJ := by
  simp only [boxJ, boxChir, tensorBar, pauliBarZ, barBlock_one, ← mul_kronecker_mul,
    one_mul, mul_one]

theorem boxJ_gamma (i : Fin 4) : boxJ * barBlock (boxGamma i) = boxGamma i * boxJ := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp only [boxJ, boxGamma_last, tensorBar, pauliBarX, barBlock_one, ← mul_kronecker_mul,
      one_mul, mul_one]
  · simp only [boxJ, boxGamma_first, tensorBar, pauliBarY, ← mul_kronecker_mul,
      one_mul, mul_one, pauliSkew, tensorNegLeft, tensorNegRight, mul_neg, neg_neg]

theorem boxGamma_orientation : boxGamma 0 * boxGamma 1 * boxGamma 2 * boxGamma 3 = boxChir := by
  have hyx : sigmaY * sigmaX = (-I) • sigmaZ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigmaY, sigmaX, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hxy : sigmaX * sigmaY = I • sigmaZ := by
    rw [show sigmaX * sigmaY = -(sigmaY * sigmaX) from pauliSwap 0 1 (by decide),
      hyx, neg_smul, neg_neg]
  change boxGamma (Fin.castSucc (0 : Fin 3)) * boxGamma (Fin.castSucc (1 : Fin 3)) *
    boxGamma (Fin.castSucc (2 : Fin 3)) * boxGamma (Fin.last 3) = _
  rw [boxGamma_first, boxGamma_first, boxGamma_first, boxGamma_last]
  change (sigmaY ⊗ₖ sigmaX) * (sigmaY ⊗ₖ sigmaY) * (sigmaY ⊗ₖ sigmaZ) *
    (sigmaX ⊗ₖ (1 : CBlock (Fin 2))) = _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    show sigmaY * sigmaY = 1 from pauliSquare 1, one_mul, mul_one, hyx, hxy,
    Algebra.smul_mul_assoc, show sigmaZ * sigmaZ = 1 from pauliSquare 2,
    smul_kronecker, kronecker_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rfl

theorem boxChir_bar : barBlock boxChir = boxChir := by
  rw [boxChir, tensorBar, pauliBarZ, barBlock_one]

theorem boxJ_commute : Commute boxJ boxChir := by
  simpa only [boxChir_bar] using boxJ_chir

end XuGap

#print axioms XuGap.boxGamma_last
#print axioms XuGap.boxGamma_first
#print axioms XuGap.boxGamma_star
#print axioms XuGap.boxGamma_square
#print axioms XuGap.boxGamma_swap
#print axioms XuGap.boxChir_star
#print axioms XuGap.boxChir_square
#print axioms XuGap.boxChir_odd
#print axioms XuGap.boxJ_star
#print axioms XuGap.boxJ_bar
#print axioms XuGap.boxJ_square
#print axioms XuGap.boxJ_chir
#print axioms XuGap.boxJ_gamma
#print axioms XuGap.boxGamma_orientation
#print axioms XuGap.boxChir_bar
#print axioms XuGap.boxJ_commute
