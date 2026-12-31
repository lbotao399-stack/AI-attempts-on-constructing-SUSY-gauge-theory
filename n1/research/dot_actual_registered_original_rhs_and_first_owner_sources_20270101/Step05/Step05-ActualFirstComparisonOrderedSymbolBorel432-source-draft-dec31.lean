import ActualComparisonCanonicalCAR432
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Actual original selected comparison/dressing lists. Each physical
word is frozen structurally on the actual selected chart, includes
its original ordered sign/contact, with measurable actual numerical
coefficient. Product of all same ordered regions, exteriorized once. -/
namespace Step17Source.Occupied.Marked
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
  MeasureTheory
noncomputable section
variable {Z F:Type*}[MeasurableSpace Z][LinearOrder F][Fintype F]

abbrev ActualFirstHeldComparisonTerm432 := (Z→ℂ) × List (SignedSlot F)

def actualFirstHeldComparisonAt432
    (r:List (List (ActualFirstHeldComparisonTerm432 (Z:=Z)(F:=F))))(z:Z):
    List (List (PhysicalComparisonTerm F)):=
  r.map (fun l=>l.map (fun t=>(t.1 z,t.2)))

def actualFirstComparisonLeftMul432 (w:ActualComparisonClifford F):
    ActualComparisonClifford F→ₗ[ℂ]ActualComparisonClifford F where
  toFun v:=w*v
  map_add' x y:=mul_add w x y
  map_smul' a x:=by simp [mul_smul_comm]

theorem actualFirstComparisonRegionLinearRead432
    (L:ActualComparisonClifford F→ₗ[ℂ]ℂ)
    (r:List (ActualFirstHeldComparisonTerm432 (Z:=Z)(F:=F)))
    (v:Z→ActualComparisonClifford F)
    (hr:∀t∈r,Measurable t.1)
    (hv:∀w:ActualComparisonClifford F,Measurable (fun z=>L (w*v z))):
    Measurable (fun z=>L (actualComparisonRegionPolynomial (r.map (fun t=>(t.1 z,t.2)))*v z)):=by
  induction r with
  | nil=>simp [actualComparisonRegionPolynomial];exact measurable_const
  | cons t r ih=>
    have he:∀z,L (actualComparisonRegionPolynomial ((t::r).map (fun t=>(t.1 z,t.2)))*v z)=
      t.1 z * L (actualComparisonCARWord t.2*v z)+
      L (actualComparisonRegionPolynomial (r.map (fun t=>(t.1 z,t.2)))*v z):=by
      intro z
      simp [actualComparisonRegionPolynomial,add_mul,smul_mul_assoc,map_smul,smul_eq_mul]
    simp_rw [he]
    exact ((hr t (by simp)).mul (hv _)).add (ih (fun a ha=>hr a (by simp [ha])))

theorem actualFirstComparisonWholeLinearReadBorel432
    (r:List (List (ActualFirstHeldComparisonTerm432 (Z:=Z)(F:=F))))
    (hr:∀l∈r,∀t∈l,Measurable t.1):
    ∀L:ActualComparisonClifford F→ₗ[ℂ]ℂ,
    Measurable (fun z=>L (actualWholeComparisonCAR (actualFirstHeldComparisonAt432 r z))):=by
  induction r with
  | nil=>intro L;exact measurable_const
  | cons a r ih=>
    intro L
    have hr' :∀l∈r,∀t∈l,Measurable t.1:=fun l hl t ht=>hr l (by simp [hl]) t ht
    change Measurable (fun z=>L
      (actualComparisonRegionPolynomial (a.map (fun t=>(t.1 z,t.2)))*
       actualWholeComparisonCAR (actualFirstHeldComparisonAt432 r z)))
    apply actualFirstComparisonRegionLinearRead432 L a _ (hr a (by simp))
    intro w
    exact ih hr' (L.comp (actualFirstComparisonLeftMul432 w))

theorem actualFirstComparisonWholeSymbolBorel432
    (r:List (List (ActualFirstHeldComparisonTerm432 (Z:=Z)(F:=F))))
    (hr:∀l∈r,∀t∈l,Measurable t.1)(out:Finset (SignedSlot F)):
    Measurable (fun z=>actualOutputCoefficient out
      (actualWholeComparisonSymbol (actualFirstHeldComparisonAt432 r z))):=by
  exact actualFirstComparisonWholeLinearReadBorel432 r hr
    ((actualOutputCoefficient out).comp actualComparisonSymbolMap)

end
end Step17Source.Occupied.Marked
