import ActualOldNativeFirstAlignedSharpCoeffMeasurable432
import Mathlib.Analysis.SpecialFunctions.Complex.Log
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {I Read:Type}
def actualOldNativeCompressionContourPoint432 (lo hi t:ℝ):ℂ:=
  (((lo+hi)/2:ℝ):ℂ)+((hi/2:ℝ):ℂ)*
    Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))
def actualOldNativeCompressionContourSpeed432 (hi t:ℝ):ℂ:=
  ((hi/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))

structure ActualOldNativeRootContourFamily432 (I Read:Type) where
  bank:ℂ→ActualCountableColorPath I I Read
  shape:∀ζ,ActualOldNativeFixedCountableShape432 (bank 0) (bank ζ)

def actualOldNativeRootLogPathCoeff432
    (A:ActualOldNativeRootContourFamily432 I Read)(lo hi:ℝ)(i:I)
    (p:(A.bank 0).Path i i):ℂ:=
  -(1/2:ℂ)*∫ t in (0:ℝ)..1,
    let ζ:=actualOldNativeCompressionContourPoint432 lo hi t
    Complex.log ζ*Matrix.trace ((A.bank ζ).coeff i i ((A.shape ζ).shape i i p))*
      actualOldNativeCompressionContourSpeed432 hi t

def actualOldNativeRootLogPathDifference432
    (raw flat:ActualOldNativeRootContourFamily432 I Read)
    (matchPath:∀i,(raw.bank 0).Path i i≃(flat.bank 0).Path i i)
    (lo hi:ℝ)(i:I)(p:(raw.bank 0).Path i i):ℂ:=
  actualOldNativeRootLogPathCoeff432 raw lo hi i p-
    actualOldNativeRootLogPathCoeff432 flat lo hi i (matchPath i p)

theorem actualOldNativeRootLogPathCoeffRead432
    (raw raw':ActualOldNativeRootContourFamily432 I Read)
    {agree:Read→Prop}(h:∀ζ,ActualCountablePathReadAgreement432 (raw.bank ζ) (raw'.bank ζ) agree)
    (hPath:∀ζ i j p,(h ζ).shape i j ((raw.shape ζ).shape i j p)=
      (raw'.shape ζ).shape i j ((h 0).shape i j p))
    (lo hi:ℝ)(i:I)(p:(raw.bank 0).Path i i)
    (hr:∀r∈(raw.bank 0).reads i i p,agree r):
    actualOldNativeRootLogPathCoeff432 raw lo hi i p=
      actualOldNativeRootLogPathCoeff432 raw' lo hi i ((h 0).shape i i p):=by
  unfold actualOldNativeRootLogPathCoeff432
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  let ζ:=actualOldNativeCompressionContourPoint432 lo hi t
  have hc: (raw.bank ζ).coeff i i ((raw.shape ζ).shape i i p)=
      (raw'.bank ζ).coeff i i ((h ζ).shape i i ((raw.shape ζ).shape i i p)):=by
    apply (h ζ).coefficient
    intro r hmem
    apply hr
    rwa [(raw.shape ζ).sameReads i i p]
  change Complex.log ζ*Matrix.trace ((raw.bank ζ).coeff i i ((raw.shape ζ).shape i i p))*
    actualOldNativeCompressionContourSpeed432 hi t=
    Complex.log ζ*Matrix.trace ((raw'.bank ζ).coeff i i ((raw'.shape ζ).shape i i ((h 0).shape i i p)))*
      actualOldNativeCompressionContourSpeed432 hi t
  rw [hc,hPath]

theorem actualOldNativeRootLogPathDifferenceRead432
    (raw raw' flat:ActualOldNativeRootContourFamily432 I Read)
    {agree:Read→Prop}(h:∀ζ,ActualCountablePathReadAgreement432 (raw.bank ζ) (raw'.bank ζ) agree)
    (hPath:∀ζ i j p,(h ζ).shape i j ((raw.shape ζ).shape i j p)=
      (raw'.shape ζ).shape i j ((h 0).shape i j p))
    (matchPath:∀i,(raw.bank 0).Path i i≃(flat.bank 0).Path i i)
    (lo hi:ℝ)(i:I)(p:(raw.bank 0).Path i i)
    (hr:∀r∈(raw.bank 0).reads i i p,agree r):
    actualOldNativeRootLogPathDifference432 raw flat matchPath lo hi i p=
      actualOldNativeRootLogPathDifference432 raw' flat (fun j=>((h 0).shape j j).symm.trans (matchPath j)) lo hi i ((h 0).shape i i p):=by
  unfold actualOldNativeRootLogPathDifference432
  rw [actualOldNativeRootLogPathCoeffRead432 raw raw' h hPath lo hi i p hr,
    Equiv.trans_apply,Equiv.symm_apply_apply]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootLogPathCoeffRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootLogPathDifferenceRead432
