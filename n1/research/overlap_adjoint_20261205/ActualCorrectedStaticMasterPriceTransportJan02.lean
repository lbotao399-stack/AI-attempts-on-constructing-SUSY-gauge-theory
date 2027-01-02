import ActualExplicitMasterNumericReentryJan02
import ActualExplicitFiniteColorPricePullJan02
import ActualCorrectedStaticPriceIsoJan02
import ActualExplicitMeasuredSymmetricReadJan02

/-! The actual master finite weighted price is the pullback of the
physical zero price. The read-agreement map and the analytic
majorant map must agree on the actual countable labels first.
Source candidate: native replay pending. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open ActualCountablePathReadAgreement432
open OriginalActualCompletePathMatrix948
variable {I J K Q R Z:Type}
variable {A B C:ActualCountableColorPath I J R}{agree:R→Prop}

/-- Master composition does not choose a second numerical label. -/
theorem actualMasterComposedShapeApplyJan02
    (m:ActualCountablePathReadAgreement432 A B (fun _=>False))
    (h:ActualCountablePathReadAgreement432 B C agree)
    (i:I)(j:J)(p:A.Path i j):
    (actualExplicitMasterComposedReadJan02 m h).shape i j p=
      h.shape i j (m.shape i j p):=rfl

/-- No assumption about equality of gauge coefficients.
The weight belongs to the ORIGINAL finite master path on both sides. -/
theorem actualMasterFinitePricePullbackJan02
    (m:ActualCountablePathReadAgreement432 A B (fun _=>False))
    (h:ActualCountablePathReadAgreement432 B C agree)
    (p:ActualColorLabelMajorantJan02 B)(q:ActualColorLabelMajorantJan02 C)
    (hprice:ActualColorLabelMajorantJan02.PriceAgree h.liftIso p q)
    (keep:∀i j,Finset (A.Path i j))(f:K≃I×Fin 3)(g:Q≃J×Fin 3)
    (i:K)(j:Q)(r:(actualOldResolvedColorPath432 A keep f g).bank.Path i j):
    actualExplicitFiniteColorWeightedPriceJan02 A B m.shape keep f g p i j r=
      actualExplicitFiniteColorWeightedPriceJan02 A C
        (actualExplicitMasterComposedReadJan02 m h).shape keep f g q i j r:=by
  unfold actualExplicitFiniteColorWeightedPriceJan02
  apply congrArg (fun x=>x * A.weight (f i).1 (g j).1 r.val)
  exact hprice _ _ (m.shape _ _ r.val)

/-- A grouped residual/end path has the same Path as its raw
product; the caller instantiates this with the actual grouped
bank iso, not an arbitrary independent path matching. -/
theorem actualStaticBlockPriceAlongBaseJan02
    (F:Z→ActualCountableColorPath I J R)(z0:Z)
    (u:∀z,ActualOldColorPathLiftIso432 (F z0) (F z))
    (b:∀i j p,∃M:ℝ,∀z,‖(F z).coeff i j ((u z).shape i j p)‖≤M)
    (h0:∀i j p,(u z0).shape i j p=p)
    (z:Z)(h:ActualOldColorPathLiftIso432 (F z0) (F z))
    (hh:∀i j p,h.shape i j p=(u z).shape i j p):
    ActualColorLabelMajorantJan02.PriceAgree h
      (actualStaticBlockMajorantJan02 F z0 u b z0)
      (actualStaticBlockMajorantJan02 F z0 u b z) := by
  intro i j p
  have e0:=actualStaticBlockMajorantSamePriceJan02 F z0 u b z0 i j p
  have ez:=actualStaticBlockMajorantSamePriceJan02 F z0 u b z i j p
  rw [h0 i j p] at e0
  rw [hh i j p]
  exact e0.trans ez.symm

end
end Step17Source.Occupied.Marked
