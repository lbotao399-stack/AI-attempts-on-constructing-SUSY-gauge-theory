import ActualHistoryC3AwayPositive432

/-! Literal C3 near harmonic: the actual entry continuity margin
transfers full harmonic positivity. Adding the true nonnegative d3
term does not reduce it. No independent fitted matrix. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder

theorem actualHistC3NearPositive432
    (F:HistMomentum→Matrix HistTwo HistTwo ℂ)(γ m C:ℝ)(hm:0<m)(hc:0≤C)(hγ:0≤γ)
    (p:HistMomentum)(hp:∀i,(p i).im=0)
    (hzero:∀z:HistThree→ℂ,m*actualHistVecNormSq432 z≤actualHistVecQuad432 (actualC3FromDefect F 0 0) z)
    (hDiff:∀i j,‖(actualC3FromDefect F 0 p-actualC3FromDefect F 0 0) i j‖≤C)
    (hBudget:(Fintype.card HistThree:ℝ)*C≤m/2):
    (actualC3FromDefect F γ p-((m/2:ℝ):ℂ) • (1:Matrix HistThree HistThree ℂ)).PosSemidef:=by
  let B:=actualC3FromDefect F 0 p
  let B0:=actualC3FromDefect F 0 0
  let D:=B-B0
  let K:ℝ:=(Fintype.card HistThree:ℝ)*C
  apply actualHistVecQuadPSD432 _ (m/2) (actualHistC3HermitianReal432 F γ p hp)
  intro z
  have h0:=hzero z
  have h:=actualHistVecBilinearEntryCap432 D C hc hDiff z z
  have hz:0≤actualHistVecNormSq432 z:=actualHistVecNormSqNonneg432 z
  change ‖actualHistVecPair432 z (D*ᵥz)‖≤K*Real.sqrt (actualHistVecNormSq432 z)*Real.sqrt (actualHistVecNormSq432 z) at h
  rw [mul_assoc,Real.mul_self_sqrt hz] at h
  have hD:-(K*actualHistVecNormSq432 z)≤actualHistVecQuad432 D z:=by
    unfold actualHistVecQuad432
    linarith [neg_abs_le (actualHistVecPair432 z (D*ᵥz)).re,Complex.abs_re_le_norm (actualHistVecPair432 z (D*ᵥz))]
  have hB:B=B0+D:=by unfold D; abel
  have hK:K*actualHistVecNormSq432 z≤m/2*actualHistVecNormSq432 z:=
    mul_le_mul_of_nonneg_right hBudget hz
  have hBbound:m/2*actualHistVecNormSq432 z≤actualHistVecQuad432 B z:=by
    rw [hB,actualHistVecQuadAdd432]
    change _≤actualHistVecQuad432 B0 z+actualHistVecQuad432 D z
    linarith
  have hg:actualC3FromDefect F γ p=B+(γ:ℂ) • ((histDnext 3 p)ᴴ*histDnext 3 p):=by
    unfold B actualC3FromDefect
    rw [actualHistDnextRealStar432 3 p hp]
    simp
  have hPSD:(((histDnext 3 p)ᴴ*histDnext 3 p):Matrix HistThree HistThree ℂ).PosSemidef:=
    Matrix.posSemidef_conjTranspose_mul_self _
  have hP:0≤actualHistVecQuad432 ((histDnext 3 p)ᴴ*histDnext 3 p) z:=
    (Complex.nonneg_iff.mp (hPSD.dotProduct_mulVec_nonneg z)).1
  rw [hg,actualHistVecQuadAdd432,actualHistVecQuadRealSmul432]
  linarith [mul_nonneg hγ hP]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistC3NearPositive432
