import OriginalActualSelectedWindowMean851
import Step05ActualFirstSelectedSourceNearFar432

/-! Same actual full own-column mean, with derivative product
prices on original selected j and Rtilde. No new global mean. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
  XuGap.ActualRowColQuadratic851
open scoped BigOperators Matrix
variable {G:Type}[Fintype G][DecidableEq G]

def actualFirstSelectedMeanLinear432 (R R1:Matrix G G ℝ)(j j1:G→ℝ):G→ℝ:=
  -(R1ᵀ *ᵥ j + Rᵀ *ᵥ j1)

def actualFirstSelectedMeanSecond432 (R R1 R2:Matrix G G ℝ)(j j1 j2:G→ℝ):G→ℝ:=
  -(R2ᵀ *ᵥ j + 2 • (R1ᵀ *ᵥ j1) + Rᵀ *ᵥ j2)

theorem actualFirstSelectedMeanValuePrice432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(j:G→ℝ)(K B:ℝ)
    (hB:0≤B)(hR:colCap (actualRtilde A O 0) K)
    (hj:∀q,|j q|≤B)(i:G):|actualFullMean A O j i|≤K*B:=by
  unfold actualFullMean
  rw [Matrix.neg_mulVec,Pi.neg_apply,abs_neg]
  exact actualRowVectorBound _ _ K B hB (show rowCap (actualRtilde A O 0)ᵀ K from hR) hj i

theorem actualFirstSelectedMeanLinearPrice432
    (R R1:Matrix G G ℝ)(j j1:G→ℝ)(K K1 B B1:ℝ)
    (hB:0≤B)(hB1:0≤B1)(hR:colCap R K)(hR1:colCap R1 K1)
    (hj:∀q,|j q|≤B)(hj1:∀q,|j1 q|≤B1)(i:G):
    |actualFirstSelectedMeanLinear432 R R1 j j1 i|≤K1*B+K*B1:=by
  unfold actualFirstSelectedMeanLinear432
  simp only [Pi.neg_apply,Pi.add_apply,abs_neg]
  exact (abs_add_le _ _).trans (add_le_add
    (actualRowVectorBound _ _ K1 B hB (show rowCap R1ᵀ K1 from hR1) hj i)
    (actualRowVectorBound _ _ K B1 hB1 (show rowCap Rᵀ K from hR) hj1 i))

theorem actualFirstSelectedMeanSecondPrice432
    (R R1 R2:Matrix G G ℝ)(j j1 j2:G→ℝ)(K K1 K2 B B1 B2:ℝ)
    (hB:0≤B)(hB1:0≤B1)(hB2:0≤B2)
    (hR:colCap R K)(hR1:colCap R1 K1)(hR2:colCap R2 K2)
    (hj:∀q,|j q|≤B)(hj1:∀q,|j1 q|≤B1)(hj2:∀q,|j2 q|≤B2)(i:G):
    |actualFirstSelectedMeanSecond432 R R1 R2 j j1 j2 i|≤
      K2*B+2*K1*B1+K*B2:=by
  unfold actualFirstSelectedMeanSecond432
  simp only [Pi.neg_apply,Pi.add_apply,Pi.nsmul_apply,abs_neg,two_nsmul]
  have h0:=actualRowVectorBound _ _ K2 B hB (show rowCap R2ᵀ K2 from hR2) hj i
  have h1:=actualRowVectorBound _ _ K1 B1 hB1 (show rowCap R1ᵀ K1 from hR1) hj1 i
  have h2:=actualRowVectorBound _ _ K B2 hB2 (show rowCap Rᵀ K from hR) hj2 i
  have hh:|(R2ᵀ *ᵥ j) i+((R1ᵀ *ᵥ j1) i+(R1ᵀ *ᵥ j1) i)+(Rᵀ *ᵥ j2) i|≤
      K2*B+(K1*B1+K1*B1)+K*B2:=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add h0 ((abs_add_le _ _).trans (add_le_add h1 h1)))) h2)
  linarith

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSelectedMeanSecondPrice432
