import ActualOrdinaryBareEllPhysicalTube432
import ActualPhysicalScalarCoverAbs432
import ActualOrdinaryBareUniformRowChoice432

/-! True ordinary-only flagship ell cover: complete absolute
sum and pointwise physical symbol reconstruction, using the
actual before-L bare analytic/positive contour and physical
coefficient rebind. No assumed lifted row summability. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set
open scoped BigOperators

def ActualFlagshipBareEllCoverAbs432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants):Prop:=
  ∀a b:HistTwo,Summable (fun z:LiftVector=>|actualFlagshipBareEllCoeff432 steps row z a b|)

theorem actualFlagshipBareEllCoverAbsFromHistory432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row):
    ActualFlagshipBareEllCoverAbs432 steps row:=by
  intro a b
  obtain ⟨hw,hDiff,hBound,hSeam⟩:=actualBareEllScalarUniformTube432 J steps hA hJ κmin hmin hκ
    row hRow a b
  let w:=actualBareUniformContourWidth432 J κmin row
  have h0:(0:HistMomentum)∈actualHistoryComplexBox432 w:=by
    intro i; simp [w,hw]; linarith [Real.pi_pos]
  have hC:0≤actualBareUniformEllCap432 J κmin row:=
    (norm_nonneg _).trans (hBound 0 h0)
  have hAbs:=actualPhysicalScalarCoverAbsFromBox432
    (actualBareEllScalar432 steps row a b) (w/2) w
    (actualBareUniformEllCap432 J κmin row) (by positivity) (by linarith) hC
    hDiff hSeam hBound
  change Summable (fun z:LiftVector=>|(actualPhysicalScalarComplexCoeff432
    (actualBareEllPhysicalScalar432 steps row a b) z).re|) at hAbs
  simpa only [actualBareEllPhysicalScalarCoeff432] using hAbs

theorem actualFlagshipBareEllPhysicalContin432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (a b:HistTwo):
    ContinuousOn (actualBareEllPhysicalScalar432 steps row a b) physicalMomentumBox ∧
      ActualPhysicalSymbolCoordSeam432 (actualBareEllPhysicalScalar432 steps row a b):=by
  obtain ⟨hw,hDiff,hBound,hSeam⟩:=actualBareEllScalarUniformTube432 J steps hA hJ κmin hmin hκ
    row hRow a b
  let w:=actualBareUniformContourWidth432 J κmin row
  have hEmb:Continuous (fun p:Momentum=>fun i=>(p i:ℂ)):=by
    apply continuous_pi; intro i
    exact Complex.continuous_ofReal.comp (continuous_apply i)
  refine ⟨hDiff.continuousOn.comp hEmb.continuousOn
    (fun p hp=>actualPhysicalBoxEmbedTube432 _ hw p hp),?_⟩
  intro p q hp hq i hSame hi
  have he:actualHistoryMomentumTranslate432 (fun j=>(p j:ℂ)) (Pi.single i 1)=
      (fun j=>(q j:ℂ)):=by
    funext j
    by_cases h:j=i
    · subst j
      simp [actualHistoryMomentumTranslate432,hi] <;> ring
    · simp [actualHistoryMomentumTranslate432,Pi.single_apply,h,hSame j h]
  have h:=hSeam (fun j=>(p j:ℂ)) i (actualPhysicalBoxEmbedTube432 w hw p hp)
    (he.symm ▸ actualPhysicalBoxEmbedTube432 w hw q hq)
  rw [he] at h
  exact h

theorem actualFlagshipBareEllPhysicalFourierHasSum432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (a b:HistTwo)(p:ActualPhysicalClosedMomentum432):
    HasSum (fun z:LiftVector=>(actualFlagshipBareEllCoeff432 steps row z a b:ℂ)*
      Complex.exp (Complex.I*(dotLift p.val z:ℂ)))
      (actualBareEllPhysicalScalar432 steps row a b p.val):=by
  obtain ⟨hc,hS⟩:=actualFlagshipBareEllPhysicalContin432 J steps hA hJ κmin hmin hκ row hRow a b
  have hAbs:=actualFlagshipBareEllCoverAbsFromHistory432 J steps hA hJ κmin hmin hκ row hRow a b
  have hReality:=actualBareEllPhysicalScalarReality432 J steps hA hJ κmin hmin hκ row hRow a b
  have h:=actualPhysicalSymbolFourierHasSum432 (actualBareEllPhysicalScalar432 steps row a b)
    hc hS hReality (by simpa only [actualBareEllPhysicalScalarCoeff432] using hAbs) p
  simpa only [actualBareEllPhysicalScalarCoeff432] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareEllCoverAbsFromHistory432
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareEllPhysicalFourierHasSum432
