import ActualModifiedHistoryMetricCompactBox432
import ActualOrdinaryEllTubeToAbsolute432

/-! Local periodicity of literal modified metric and actual ell
root on the overlap of the actual principal real cubes. This
is exactly the bounded physical contour seam receipt, not a
false global period for totalized principal split. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHistDnextPeriod432 (r:ℕ)(p:HistMomentum)(d:ActualHistoryIntShift432):
    histDnext r (actualHistoryMomentumTranslate432 p d)=histDnext r p:=by
  ext i j
  simp [histDnext,actualHistQPeriod432]

theorem actualHistDnextStarPeriod432 (r:ℕ)(p:HistMomentum)(d:ActualHistoryIntShift432):
    histDnextStar r (actualHistoryMomentumTranslate432 p d)=histDnextStar r p:=by
  simp [histDnextStar,actualHistoryNegTranslate432,actualHistDnextPeriod432]

theorem actualModifiedHistoryHSeamFromRegular432
    (S:ActualDiagonalPoleSplit)(σ:ℝ)(p:HistMomentum)(d:ActualHistoryIntShift432)
    (hH:actualRegularHsymbol S (actualHistoryMomentumTranslate432 p d)=actualRegularHsymbol S p):
    actualModifiedH S σ (actualHistoryMomentumTranslate432 p d)=actualModifiedH S σ p:=by
  simp [actualModifiedH,actualModifiedHinv,hH,actualHistDnextStarPeriod432,actualHistDnextPeriod432]

theorem actualEllSymbolSeamFromRegular432
    (S:ActualDiagonalPoleSplit)(σ cd:ℝ)(bounds:ActualRootBounds)
    (p:HistMomentum)(d:ActualHistoryIntShift432)
    (hH:actualRegularHsymbol S (actualHistoryMomentumTranslate432 p d)=actualRegularHsymbol S p):
    actualEllSymbol S σ cd bounds (actualHistoryMomentumTranslate432 p d)=
      actualEllSymbol S σ cd bounds p:=by
  ext i j
  unfold actualEllSymbol actualPositiveContourRoot
  simp_rw [actualModifiedHistoryHSeamFromRegular432 S σ p d hH]

/-- Exact actual regular H seam on overlapping principal boxes.
It follows from the already proved actual real seam and local
holomorphic identity theorem, not global formula periodicity. -/
def ActualRegularHistoryHLocalSeam432 (steps:List ActualOrdinaryHistoryStep)(w:ℝ):Prop:=
  ∀p:HistMomentum,∀i:Fin 4,
    p∈actualHistoryComplexBox432 w→
      actualHistoryMomentumTranslate432 p (Pi.single i 1)∈actualHistoryComplexBox432 w→
    actualRegularHsymbol (actualDiagonalHistory steps)
      (actualHistoryMomentumTranslate432 p (Pi.single i 1))=
      actualRegularHsymbol (actualDiagonalHistory steps) p

end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex
open scoped BigOperators

/-- Literal actual partial Fourier contour side period within the
actual bounded box. No hper at arbitrary complex points. -/
theorem actualEllPhysicalPeriodFromRegularLocalSeam432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η w:ℝ)(hη:0≤η)(hw:η<w)
    (hH:ActualRegularHistoryHLocalSeam432 steps w):
    ActualEllPhysicalPeriod432 steps row η:=by
  intro z S i hi y hy v hv
  let base:=actualEllPartialPoint432 η z S (i.insertNth 0 y)
  let p:=Function.update base i (((-Real.pi:ℝ):ℂ)+(v:ℂ)*Complex.I)
  let q:=Function.update base i ((Real.pi:ℂ)+(v:ℂ)*Complex.I)
  have hp:p∈actualHistoryComplexBox432 w:=by
    change p∈actualEllPhysicalTube432 w
    apply actualEllSlicePointTube432 η w hη hw z S i y hy
    exact ⟨by rw [uIcc_of_le (show -Real.pi≤Real.pi by linarith [Real.pi_pos])]; simp [Real.pi_pos.le],by simpa using hv⟩
  have hq:q∈actualHistoryComplexBox432 w:=by
    change q∈actualEllPhysicalTube432 w
    apply actualEllSlicePointTube432 η w hη hw z S i y hy
    exact ⟨by rw [uIcc_of_le (show -Real.pi≤Real.pi by linarith [Real.pi_pos])]; simp [Real.pi_pos.le],by simpa using hv⟩
  have hpq:actualHistoryMomentumTranslate432 p (Pi.single i 1)=q:=by
    funext j
    by_cases hj:j=i <;>
      simp [p,q,actualHistoryMomentumTranslate432,Pi.single_apply,hj,
        Function.update_self,Function.update_of_ne] <;> ring
  have h:=hH p i hp (hpq.symm ▸ hq)
  have he:=actualEllSymbolSeamFromRegular432 (actualDiagonalHistory steps)
    row.σfine row.cdfine row.fineRoot p (Pi.single i 1) h
  rw [hpq] at he
  exact he

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualEllPhysicalPeriodFromRegularLocalSeam432
