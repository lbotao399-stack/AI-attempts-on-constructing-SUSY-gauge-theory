/-! INSERT after actualExplicitMasterShortRadialEndpointReceiptJan02
in the actual master. Exact literal table seam and same historical
identity tagged raw Qcopy on the selected stored weak bonds. The
only weak antecedent is the genuine complete local physical frame
ball, supplied by the original all-channel weak theorem, not by
a numerical equality of or assumption about Q values. Source-only. -/

theorem actualExplicitMasterLiteralRadialTableAtVJan02:
    actualExplicitMasterLiteralRadialTableJan02 literalI literalSeamAll V=T:=by
  cases literalI
  exact (eq_of_heq literalT0Receipt).symm

/-- The Paper G uses the chosen T.sites identity table. The native
fresh Qcopy uses the literal Tn identity table before its chosen
z is evaluated. Choosing same-Borel updates ONLY z; both G's
physical geometric fields (lift,r0 and all path/patch/member/decoder
fields) are literally unchanged. After the exact native tag cast
and T seam, the actual raw predictor is the SAME expression. -/
theorem actualExplicitMasterFreshQcopyRawPredictorJan02
    (hQcopy:Qcopy=actualExplicitMasterFreshQcopyJan02 literalI):
    Qcopy=rawPredictor432 G
      (centeredReplica (n:=N.val) C.gaugeStep.L V)
      (actualExplicitOuterSampleSiteTagJan02 sample)
      (actualExplicitOuterSampleBondTagJan02 sample) hδ:=by
  cases literalI
  have hT:=eq_of_heq literalT0Receipt
  rw [hQcopy]
  cases hT
  rfl

/-- Exact unmasked min-Q equals the chosen raw Qcopy on each
required physical STORED representative, provided the original
strict endpoint/bond weak tests have passed on that same copied
physical field and same sampled law. This never redefines Qcopy
on other rough bonds. -/
theorem actualExplicitMasterAnalyticMinQcopyAtWeakJan02
    (hQcopy:Qcopy=actualExplicitMasterFreshQcopyJan02 literalI)
    (e:Link M.val)
    (hL:rawSiteOK432 G (centeredReplica (n:=N.val) C.gaugeStep.L V) e.1)
    (hR:rawSiteOK432 G (centeredReplica (n:=N.val) C.gaugeStep.L V) (advance e.1 e.2))
    (hB:rawBondOK432 G (centeredReplica (n:=N.val) C.gaugeStep.L V)
      (actualExplicitOuterSampleSiteTagJan02 sample) e):
    actualOldAnalyticMinQ432 G (centeredReplica (n:=N.val) C.gaugeStep.L V) e=Qcopy e:=by
  rw [actualExplicitMasterFreshQcopyRawPredictorJan02 literalI hQcopy]
  exact actualOldAnalyticMinQ_eq432 G _
    (actualExplicitOuterSampleSiteTagJan02 sample)
    (actualExplicitOuterSampleBondTagJan02 sample) hδ e hL hR hB

/-- Physical signed stored representative is decoded before
testing local weak guards. Negative orientation then applies
the SAME inverse to the two identical stored values. -/
theorem actualExplicitMasterAnalyticMinQcopySignedWeakJan02
    (hQcopy:Qcopy=actualExplicitMasterFreshQcopyJan02 literalI)
    (h:ActualFirstSignedChannel432)(b:RegisteredBond M.val)
    (hW:let e:=actualOldNativeAffineSignedStored432 h b
       let U:=centeredReplica (n:=N.val) C.gaugeStep.L V
       rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧
         rawBondOK432 G U (actualExplicitOuterSampleSiteTagJan02 sample) e):
    actualOldOrdinarySignedNativeField432 M C.cutC
      (actualOldAnalyticMinQ432 G (centeredReplica (n:=N.val) C.gaugeStep.L V)) h b=
      actualOldOrdinarySignedNativeField432 M C.cutC Qcopy h b:=by
  rw [actualNativePaperSignedFieldJan02,actualNativePaperSignedFieldJan02]
  unfold actualOldNativeAffineSignedField432
  rw [actualExplicitMasterAnalyticMinQcopyAtWeakJan02 literalI hQcopy
    (actualOldNativeAffineSignedStored432 h b) hW.1 hW.2.1 hW.2.2]

/-! The remaining true hW is the strict original
ActualOldNativeAllChannelCopiedWeakGaugeBall432 / same-reference
protected source, specialized to identity channel and physical stored
representative, with actual complete coarse ball, true chosen site
and bond tag member decoder, and original weak thresholds.
Do not infer hW merely from actualGeneratedSelectedRow: that test
checks geometry/default no-hole, not all-order compact minimizer
and bond nonzero. Full geometry receipt precedes choosing short. -/
