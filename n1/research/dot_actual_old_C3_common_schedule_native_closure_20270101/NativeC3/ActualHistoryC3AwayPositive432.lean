import ActualHistoryC3EntryBilinearBound432
import ActualHistoryC3GammaYoung432

/-! Genuine off-harmonic positivity of literal C3 once the actual
entry and range budgets are paid. Actual d3 complement contribution
and actual physical coordinate count determine gamma. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder

theorem actualHistVecQuadExpand432 {I:Type}[Fintype I](B:Matrix I I ℂ)(x y:I→ℂ):
    actualHistVecQuad432 B (x+y)=actualHistVecQuad432 B x+actualHistVecQuad432 B y+
      (actualHistVecPair432 x (B*ᵥ y)).re+(actualHistVecPair432 y (B*ᵥ x)).re:=by
  unfold actualHistVecQuad432 actualHistVecPair432
  rw [Matrix.mulVec_add,star_add,add_dotProduct,dotProduct_add,dotProduct_add]
  simp only [Complex.add_re]
  ring

theorem actualHistVecQuadAdd432 {I:Type}[Fintype I](B C:Matrix I I ℂ)(z:I→ℂ):
    actualHistVecQuad432 (B+C) z=actualHistVecQuad432 B z+actualHistVecQuad432 C z:=by
  unfold actualHistVecQuad432 actualHistVecPair432
  simp only [Matrix.add_mulVec,dotProduct_add,Complex.add_re]

theorem actualHistVecQuadRealSmul432 {I:Type}[Fintype I](B:Matrix I I ℂ)(g:ℝ)(z:I→ℂ):
    actualHistVecQuad432 ((g:ℂ) • B) z=g*actualHistVecQuad432 B z:=by
  unfold actualHistVecQuad432 actualHistVecPair432
  simp only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem actualHistC3GammaEnergy432 (p:HistMomentum)(hp:histQ p≠0)(z:HistThree→ℂ):
    actualHistVecQuad432 ((histDnext 3 p)ᴴ*histDnext 3 p) z=
      actualHistQNormSq432 p*actualHistVecNormSq432 (actualHistC3ComplementPart432 p z):=by
  let x:=actualHistC3RangePart432 p z
  let y:=actualHistC3ComplementPart432 p z
  let C:Matrix HistThree HistThree ℂ:=(histDnext 3 p)ᴴ*histDnext 3 p
  have hxy:x+y=z:=actualHistC3ProjectionSum432 p hp z
  have hx:C*ᵥx=0:=by
    unfold C x
    rw [←Matrix.mulVec_mulVec,actualHistC3RangePartKernel432,Matrix.mulVec_zero]
  have hy:C*ᵥy=(actualHistQNormSq432 p:ℂ) • y:=actualHistC3ComplementPartEigen432 p z
  have horth:star x ⬝ᵥ y=0:=actualHistC3Orthogonal432 p z
  change actualHistVecQuad432 C z=actualHistQNormSq432 p*actualHistVecNormSq432 y
  calc
    _=actualHistVecQuad432 C (x+y):=by rw [hxy]
    _=_:=by
      unfold actualHistVecQuad432 actualHistVecPair432
      rw [Matrix.mulVec_add,hx,hy,zero_add,star_add,add_dotProduct,dotProduct_smul,dotProduct_smul,horth,smul_zero,zero_add]
      have h:=actualHistVecPairSelf432 y
      change star y ⬝ᵥ y=_ at h
      rw [h]
      simp [smul_eq_mul,Complex.mul_re]

theorem actualHistC3AwayPositive432
    (F:HistMomentum→Matrix HistTwo HistTwo ℂ)(p:HistMomentum)(hp:∀i,(p i).im=0)
    (hq:histQ p≠0)(m C δ γ:ℝ)(hm:0<m)(hc:0≤C)(hδ:0<δ)(hγ:0≤γ)
    (hgap:δ^2≤actualHistQNormSq432 p)
    (hEntry:∀i j,‖actualC3FromDefect F 0 p i j‖≤C)
    (hRange:∀u:HistTwo→ℂ,m*actualHistVecNormSq432 (histDnext 2 p*ᵥu)≤
      actualHistVecQuad432 (actualC3FromDefect F 0 p) (histDnext 2 p*ᵥu))
    (hBudget:let K:ℝ:=(Fintype.card HistThree:ℝ)*C
      K+2*K^2/m+m/2≤γ*δ^2):
    (actualC3FromDefect F γ p-((m/2:ℝ):ℂ) • (1:Matrix HistThree HistThree ℂ)).PosSemidef:=by
  apply actualHistVecQuadPSD432 _ (m/2) (actualHistC3HermitianReal432 F γ p hp)
  intro z
  let x:=actualHistC3RangePart432 p z
  let y:=actualHistC3ComplementPart432 p z
  let B:=actualC3FromDefect F 0 p
  let K:ℝ:=(Fintype.card HistThree:ℝ)*C
  let X:=Real.sqrt (actualHistVecNormSq432 x)
  let Y:=Real.sqrt (actualHistVecNormSq432 y)
  have hxy:x+y=z:=actualHistC3ProjectionSum432 p hq z
  have hxx:X^2=actualHistVecNormSq432 x:=Real.sq_sqrt (actualHistVecNormSqNonneg432 x)
  have hyy:Y^2=actualHistVecNormSq432 y:=Real.sq_sqrt (actualHistVecNormSqNonneg432 y)
  have hu:=actualHistThreeFormKernelRange432 p hq x (actualHistC3RangePartKernel432 p z)
  obtain ⟨u,hu⟩:=hu
  have hRx:m*X^2≤actualHistVecQuad432 B x:=by
    rw [hxx,←hu];exact hRange u
  have hxyNorm:actualHistVecNormSq432 z=X^2+Y^2:=by
    rw [hxx,hyy];exact actualHistC3HodgeNorm432 p hq z
  have ha:=actualHistVecBilinearEntryCap432 B C hc hEntry x y
  have hb:=actualHistVecBilinearEntryCap432 B C hc hEntry y x
  have hcy:=actualHistVecBilinearEntryCap432 B C hc hEntry y y
  have hLowXY:-(K*X*Y)≤(actualHistVecPair432 x (B*ᵥy)).re:=by
    change ‖actualHistVecPair432 x (B*ᵥy)‖≤K*X*Y at ha
    linarith [neg_abs_le (actualHistVecPair432 x (B*ᵥy)).re, Complex.abs_re_le_norm (actualHistVecPair432 x (B*ᵥy))]
  have hLowYX:-(K*Y*X)≤(actualHistVecPair432 y (B*ᵥx)).re:=by
    change ‖actualHistVecPair432 y (B*ᵥx)‖≤K*Y*X at hb
    linarith [neg_abs_le (actualHistVecPair432 y (B*ᵥx)).re, Complex.abs_re_le_norm (actualHistVecPair432 y (B*ᵥx))]
  have hLowYY:-(K*Y^2)≤actualHistVecQuad432 B y:=by
    unfold actualHistVecQuad432
    have hh:=Complex.abs_re_le_norm (actualHistVecPair432 y (B*ᵥy))
    change ‖actualHistVecPair432 y (B*ᵥy)‖≤K*Y*Y at hcy
    nlinarith [neg_abs_le (actualHistVecPair432 y (B*ᵥy)).re]
  have hBz:m*X^2-2*K*X*Y-K*Y^2≤actualHistVecQuad432 B z:=by
    rw [←hxy,actualHistVecQuadExpand432];nlinarith
  have hG:γ*δ^2*Y^2≤γ*actualHistQNormSq432 p*Y^2:=by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap hγ) (sq_nonneg _)
  have hg:actualC3FromDefect F γ p=B+(γ:ℂ) • ((histDnext 3 p)ᴴ*histDnext 3 p):=by
    unfold B actualC3FromDefect
    rw [actualHistDnextRealStar432 3 p hp]
    simp
  rw [hxyNorm,hg,actualHistVecQuadAdd432,actualHistVecQuadRealSmul432,actualHistC3GammaEnergy432 p hq z,←hyy]
  have hY:=actualHistC3GammaYoung432 m K δ γ X Y hm hBudget
  nlinarith

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistC3AwayPositive432
