import Step05ActualFirstCorrectedCompressionLiteralLabels432
import ActualOldFirstPrimitivePathRelation432

/-! Literal original primitive label identities: true variable
column, H band, bare capped block and its ordered series. Numerical
fields do not enter Path. For bare series both branches of the
actual fixed block-index test remain present as their own labels;
the inactive branch is the original empty path. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (U V:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
variable (hr:∀e,(∀b∈r e,agree b)→U e=V e)

theorem actualFirstVariableSmoothLiteralLabels432(L m:ℕ):
    LiteralLabels (actualFirstVariableSmoothReadAgreement432 (M:=M)
      U V cut r stride a hr L m):=⟨rfl,fun _ _ _=>HEq.rfl⟩

theorem actualFirstVariableBandTransportLiteralLabels432(W m:ℕ)(hW:0<W):
    LiteralLabels (actualFirstVariableBandTransportReadAgreement432 U V cut r stride a hr W m hW):=
  ⟨rfl,fun _ _ _=>HEq.rfl⟩

theorem actualFirstVariableBandErrorLiteralLabels432(W m:ℕ)(hW:0<W)(η K:ℝ):
    LiteralLabels (actualFirstVariableBandErrorReadAgreement432 U V cut r stride a hr W m hW η K):=
  ⟨rfl,fun _ _ _=>HEq.rfl⟩

theorem actualFirstVariableBandProjectionLiteralLabels432(W m:ℕ)(hW:0<W)(η K:ℝ):
    LiteralLabels (actualFirstVariableBandProjectionReadAgreement432 U V cut r stride a hr W m hW η K):=
  literal_scale (1/2) (literal_add (literal_refl _) (literal_mul
    (actualFirstVariableBandTransportLiteralLabels432 U V cut r stride a hr W m hW)
    (literal_series actualBandBinomialCoefficient (fun j=>literal_pow
      (actualFirstVariableBandErrorLiteralLabels432 U V cut r stride a hr W m hW η K) j))))

theorem actualFirstVariableCorrectorLiteralLabels432(L m:ℕ)(hL:0<L)(ζ:ℂ):
    LiteralLabels (actualFirstVariableCorrectorReadAgreement432 (M:=M)
      U V cut r a hr L m hL ζ):=⟨rfl,fun _ _ _=>HEq.rfl⟩

theorem actualFirstVariableParticleLiteralLabels432(L m:ℕ)(hL:0<L):
    LiteralLabels (actualFirstVariableParticleReadAgreement432 (M:=M) U V cut r a hr L m hL):=
  ⟨rfl,fun _ _ _=>HEq.rfl⟩

theorem actualFirstVariableHoleLiteralLabels432(L m:ℕ)(hL:0<L):
    LiteralLabels (actualFirstVariableHoleReadAgreement432 (M:=M) U V cut r a hr L m hL):=
  ⟨rfl,fun _ _ _=>HEq.rfl⟩

theorem actualFirstBareColorBlockLiteralLabels432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)(hA:YM.CF.Lat.Strict A rad):
    LiteralLabels (actualOldBareColorBlockReadAgreement432 U V r stride a hr A rad hA):=
  ⟨rfl,fun _ _ _=>HEq.rfl⟩

/-- Native countable label lemma for the two actual bare subseries.
The original block-index test is independent of both physical
fields. This is the pointwise label induction, not just a type
cardinality comparison. -/
theorem actualFirstBareColorProjectionLiteralLabels432:
    LiteralLabels (actualOldBareColorProjectionReadAgreement432 U V cut r stride a hr):=by
  unfold actualOldBareColorProjectionReadAgreement432
  apply literal_scale
  apply literal_add (literal_refl _)
  apply literal_scale
  apply literal_mul (actualFirstBareColorBlockLiteralLabels432 _ _ _ _ _ _ _ _ _)
  apply literal_series
  intro j
  apply literal_series
  intro r0
  by_cases h:r0<actualBareSignBlockLength
  · simpa [h] using literal_mul
      (literal_pow (actualFirstBareColorBlockLiteralLabels432 U V r stride a hr
        (fun W=>actualBareCutCappedPower cut W actualBareSignBlockLength)
        (2*actualBareSignBlockLength) (by simpa [mul_comm] using
          actualOldBareCutCappedStrict432 cut actualBareSignBlockLength)) j)
      (literal_pow (actualFirstBareColorBlockLiteralLabels432 U V r stride a hr
        (actualBareCutSlack cut) 2 (actualOldBareCutSlackStrict432 cut)) r0)
  · simpa [h] using (literal_refl (agree:=agree)
      (ActualCountableColorPath.zero:ActualCountableColorPath (SpinSite N) (SpinSite N) Read))

end Step17Source.Occupied.Marked
