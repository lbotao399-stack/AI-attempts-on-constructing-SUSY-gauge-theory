import Step05ActualFirstHeldCorrectedJointSpectralBorel432

/-! Exact first corrected original contour closed scalar coefficient
on joint held physical parameter × original contour time. The
actual root and same Path label are independent of ζ, preserving
the original complete physical log trace (−1/2, same flat once). -/
namespace Step17Source.Occupied.Marked
open MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N M:ℕ+}{Read:Type}
variable (W X:Z→Paper.GaugeField N)(Ustar:Z→Paper.GaugeField M)
variable (hW:∀e,Measurable (fun z=>W z e))(hX:∀e,Measurable (fun z=>X z e))
variable (hUs:∀e,Measurable (fun z=>Ustar z e))
variable (z0:Z)(L m:ℕ)(hL:0<L)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readW readX:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
variable (wave:ℂ)(lo hi:ℝ)
local notation "A" => fun z=>actualFirstVariableCorrectedContour L m hL (W z) (X z) (Ustar z)
  cutF cutC η K a readW readX readC wave
local notation "F" => fun z:Z=>actualFirstVariableCorrectedContour L m hL (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a readW readX readC 0
local notation "T" => Z×ℝ
local notation "ζ" => fun x:T=>actualCompressionContourPoint lo hi x.2
local notation "R" => actualFirstHeldCorrectedJointResolvent432 (fun x:T=>W x.1) (fun x:T=>X x.1)
  (fun x:T=>Ustar x.1) (z0,0) L m hL cutF cutC η K a readW readX readC ζ wave

theorem actualFirstCorrectedContourCoeffJointBorel432 (i j:SpinCompression N M)
    (p:((A z0).bank 0).Path i j)(b c:Fin 3)
    (hGram:∀u v:ActualCellCompression L,Measurable (fun p:T×(Fin 4→ℝ)=>
      actualFirstVariableCellGram L m hL (fun μ=>(p.2 μ:ℂ)) u v)):
    Measurable (fun x:T=>((A x.1).bank (ζ x)).coeff i j
      ((A x.1).sameShape (ζ x) i j ((Equiv.refl _) p)) b c):=by
  have hz:Measurable ζ:=by unfold actualCompressionContourPoint;fun_prop
  have hR:=actualFirstHeldCorrectedJointResolventBorel432
    (fun x:T=>W x.1) (fun x:T=>X x.1) (fun x:T=>Ustar x.1)
    (fun e=>(hW e).comp measurable_fst) (fun e=>(hX e).comp measurable_fst)
    (fun e=>(hUs e).comp measurable_fst) (z0,0) L m hL cutF cutC η K a readW readX readC ζ hz hGram wave
  have he:∀x:T,R.coeff x i j p b c=((A x.1).bank (ζ x)).coeff i j
      ((A x.1).sameShape (ζ x) i j ((Equiv.refl _) p)) b c:=by
    intro x
    have hh:=actualFirstHeldCorrectedJointResolventAt432
      (fun x:T=>W x.1) (fun x:T=>X x.1) (fun x:T=>Ustar x.1)
      (z0,0) L m hL cutF cutC η K a readW readX readC ζ wave x
    -- The common actual path type is definitional in this original
    -- source. Rewrite the entire evaluated bank, retaining p with
    -- its dependent type, rather than forming an arbitrary B↦B.coeff p.
    change (R.at x).coeff i j p b c=
      (actualFirstVariableCorrectedResolvent L m hL (W x.1) (X x.1) (Ustar x.1)
        cutF cutC η K a readW readX readC wave (ζ x)).coeff i j p b c
    rw [hh]
  simp_rw [←he]
  exact hR i j p b c

theorem actualFirstCorrectedRootLogDifferenceBorel432 (i:SpinCompression N M)
    (p:((A z0).bank 0).Path i i)
    (hlog:Measurable (fun t:ℝ=>Complex.log (actualCompressionContourPoint lo hi t)))
    (hGram:∀u v:ActualCellCompression L,Measurable (fun p:T×(Fin 4→ℝ)=>
      actualFirstVariableCellGram L m hL (fun μ=>(p.2 μ:ℂ)) u v)):
    Measurable (fun z=>actualRootLogPathDifference (A z) (F z)
      (fun _=>Equiv.refl _) lo hi i ((Equiv.refl _) p)):=by
  apply actualFirstRootLogPathDifferenceBorel432 A i (((A z0).bank 0).Path i i)
    (fun _=>Equiv.refl _) lo hi F (fun _ _=>Equiv.refl _) p hlog
  · exact fun b c=>actualFirstCorrectedContourCoeffJointBorel432 W X Ustar hW hX hUs
      z0 L m hL cutF cutC η K a readW readX readC wave lo hi i i p b c hGram
  · exact fun b c=>actualFirstCorrectedContourCoeffJointBorel432
      (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>measurable_const) (fun _=>measurable_const)
      (fun _=>measurable_const) z0 L m hL cutF cutC η K a readW readX readC 0 lo hi i i p b c hGram

/-- Literal original finite closed-scalar root resolver. Its one
author scalar anchor and the original kept root/path subtype are
unchanged; no factor 12 or extra frozen-law determinant. -/
def actualFirstHeldCorrectedContourScalarFinite432
    (keep:Finset (ActualPhysicalContourRootKey (A z0))):
    ActualHeldPathFamily Z (Paper.ActualAuthorGeneratedExteriorRead432.Slot M)
      (Paper.ActualAuthorGeneratedExteriorRead432.Slot M) where
  shape:=actualPhysicalContourScalarFiniteBank (A z0) (F z0) (fun _=>Equiv.refl _)
    L cutC lo hi keep
  coeff z i j p:=actualRootLogPathDifference (A z) (F z) (fun _=>Equiv.refl _)
    lo hi p.val.val.1 p.val.val.2

theorem actualFirstHeldCorrectedContourScalarFiniteAt432
    (keep:Finset (ActualPhysicalContourRootKey (A z0)))(z:Z):
    (actualFirstHeldCorrectedContourScalarFinite432 W X Ustar z0 L m hL cutF cutC η K a
      readW readX readC wave lo hi keep).at z=
      actualPhysicalContourScalarFiniteBank (A z) (F z) (fun _=>Equiv.refl _) L cutC lo hi keep:=rfl

theorem actualFirstHeldCorrectedContourScalarFiniteBorel432
    (keep:Finset (ActualPhysicalContourRootKey (A z0)))
    (hlog:Measurable (fun t:ℝ=>Complex.log (actualCompressionContourPoint lo hi t)))
    (hGram:∀u v:ActualCellCompression L,Measurable (fun p:T×(Fin 4→ℝ)=>
      actualFirstVariableCellGram L m hL (fun μ=>(p.2 μ:ℂ)) u v)):
    actualHeldPathBorel432 (actualFirstHeldCorrectedContourScalarFinite432 W X Ustar z0 L m hL cutF cutC
      η K a readW readX readC wave lo hi keep):=by
  intro i j p
  exact actualFirstCorrectedRootLogDifferenceBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
    η K a readW readX readC wave lo hi p.val.val.1 p.val.val.2 hlog hGram


end
end Step17Source.Occupied.Marked
