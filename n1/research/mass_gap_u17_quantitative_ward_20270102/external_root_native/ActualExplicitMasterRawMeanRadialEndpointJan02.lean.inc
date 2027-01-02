/-! INSERT IN ActualExplicitTwoPhaseDirectProvenanceJan02.lean immediately
after actualExplicitMasterRadialEndpointRowsJan02; IMPORT
ActualCorrectedRadialFineNoFrozenEndpointJan02 at the top. This fragment
uses the exact existing master section parameters and local notation.
Source-only, not an independently compilable module. -/

/-- The exact physical active image in this master has no coordinate
at a numerical raw link omitted from its own Fargs. This is a source
fact from the original active subtype, not an assumed hFine equality. -/
theorem actualExplicitMasterRawNonargNoLocJan02
    (P0:Packet)(e:Link N.val)(he:e∈P0.raw)
    (hf:e∉actualCorrectedProfileFineArgsJan02 wMaster activeMaster P0)(c:Fin 3):
    ¬∃i:Act,wMaster.loc i=(e,c):=by
  rintro ⟨i,hi⟩
  have hact:actualActiveLink sites C.gaugeStep.L r Tree (wMaster.loc i).1=true:=by
    simpa [actualOldOrdinaryNativeWindows432,actualOldOrdinaryActiveCols432] using i.property
  rw [hi] at hact
  apply hf
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hact⟩)

/-- Derive the frozen-debit zero premise of the exact existing row
endpoint theorem from the actual complete POSSIBLE column footprint.
Never decide support by a numerical coefficient at one field. -/
theorem actualExplicitMasterRadialEndpointRowsNoFrozenJan02(anchor:Key)(σ:Signature)
    (localRows:Finset (ActualOldAllChannelInputRow432 N M))
    (Qone:Config M.val)
    (hQ:∀ h:ActualFirstSignedChannel432,∀ b:RegisteredBond M.val,
      (∃c:Fin 3,(h,.inr (b,c))∈localRows)→OG.selected h (.inr (b,0))=true→
      actualOldOrdinarySignedNativeField432 M C.cutC Qone h b=
        actualOldOrdinarySignedNativeField432 M C.cutC Qcopy h b)
    (hF:∀a∈localRows,OG.selected a.1 a.2=true→
      ∀e∈actualOldAffinePotentialPhysical432 T cut a,
        actualFrozenLink sites C.gaugeStep.L r Tree e=false):
    let Aσ:=actualExplicitGlobalMasterPhysicalChartJan02 anchor σ
    let Dcopy:=fun h=>(actualExplicitCopiedInputQJan02 S.template V v cut Qcopy h).eval
    actualCorrectedRadialShortRowsJan02 S.template Aσ v cut OG.selected localRows V T Qone=
      actualCorrectedShortAffineRowsJan02 Aσ Dcopy OG.selected localRows:=by
  apply actualExplicitMasterRadialEndpointRowsJan02 anchor σ localRows Qone hQ
  intro a ha hs q
  by_cases hq:q.1∈actualOldAffinePotentialPhysical432 T cut a
  · right
    simp [actualOldOrdinaryFrozenVec432,hF a ha hs q.1 hq]
  · left
    exact actualExplicitRawLQOutsideJan02 S.template V T v cut Qcopy a q hq

/-- Exact same original local short branch receipt. Its table
condition is the actual source's literal T0 equality at V, not
a fresh fit or generic endpoint ENERGY identity. -/
structure ActualExplicitMasterShortRadialEndpointReceiptJan02
    (P0:Packet)(localRows:Finset (ActualOldAllChannelInputRow432 N M))
    (g:Site M.val→SU2) where
  coarseChart:∀e∈actualCorrectedProfileCoarseArgsJan02 C.gaugeStep P0,
    chord (g e.1*V e*(g (advance e.1 e.2))⁻¹)<2
  literalTable:actualExplicitMasterLiteralRadialTableJan02 literalI literalSeamAll V=T
  numericalNoFrozen:∀e∈P0.raw,actualFrozenLink sites C.gaugeStep.L r Tree e=false
  selectedPotentialNoFrozen:∀a∈localRows,OG.selected a.1 a.2=true→
    ∀e∈actualOldAffinePotentialPhysical432 T cut a,
      actualFrozenLink sites C.gaugeStep.L r Tree e=false
  signedCopiedQ:∀h:ActualFirstSignedChannel432,∀b:RegisteredBond M.val,
    (∃c:Fin 3,(h,.inr (b,c))∈localRows)→OG.selected h (.inr (b,0))=true→
    actualOldOrdinarySignedNativeField432 M C.cutC
      (actualOldAnalyticMinQ432 G (centeredReplica (n:=N.val) C.gaugeStep.L V)) h b=
      actualOldOrdinarySignedNativeField432 M C.cutC Qcopy h b

/-- Literal original direct unprofiled RawShort worker, exactly
the Dan/current held in actualExplicitMasterRawShortClassMayerJan02. -/
def actualExplicitMasterRawShortClassEndpointEnergyJan02(anchor:Key)(σ:Signature)
    (p:Rraw)(z:(actualExplicitGlobalMasterPhysicalChartJan02 anchor σ).used→ℝ):ℂ:=
  let Aσ:=actualExplicitGlobalMasterPhysicalChartJan02 anchor σ
  let P0:=actualExplicitMasterRawShortProfileBaseJan02 p
  let direct:=actualExplicitMasterRawShortDirectRowsJan02 p
  let Fargs:=actualCorrectedProfileFineArgsJan02 wMaster activeMaster P0
  let localRows:=actualCorrectedShortLocalAffineRowsJan02 T cut sites r Tree Aσ.w direct Fargs
  let Dcopy:=fun h=>(actualExplicitCopiedInputQJan02 S.template V v cut Qcopy h).eval
  let Uan:=actualCorrectedShortAffineNativeFieldJan02 Aσ Dcopy OG.selected localRows UF Aσ.frozen z
  let Qan:=actualOldAnalyticMinQ432 G Uan
  let Dan:=fun h=>(registeredOrdinaryInput (actualOldDiagonalHistory432 C.gaugeHs)
    C.gaugeStep C.row v
    (actualOldOrdinarySignedNativeField432 N Aσ.cut Uan h)
    (actualOldOrdinarySignedNativeField432 N Aσ.cut Aσ.Ubar h)
    (actualOldOrdinarySignedNativeField432 M C.cutC V h)
    (actualOldOrdinarySignedNativeField432 M C.cutC Qan h) cut).eval
  (actualOldAnalyticPairedRawEnergy432 Dan OG.w OG.selected
    (actualCorrectedShortAffineCurrentJan02 Aσ Dcopy OG.selected localRows z) p.val.1 p.val.2:ℂ)

def actualExplicitMasterRawShortClassOuterJan02(anchor:Key)(σ:Signature)
    (p:Rraw)(χout:ℝ→ℝ)(CL:ℝ)(dout:ℕ)
    (z:(actualExplicitGlobalMasterPhysicalChartJan02 anchor σ).used→ℝ):ℝ:=
  let Aσ:=actualExplicitGlobalMasterPhysicalChartJan02 anchor σ
  let P0:=actualExplicitMasterRawShortProfileBaseJan02 p
  let direct:=actualExplicitMasterRawShortDirectRowsJan02 p
  let Fargs:=actualCorrectedProfileFineArgsJan02 wMaster activeMaster P0
  let Cargs:=actualCorrectedProfileCoarseArgsJan02 C.gaugeStep P0
  let localRows:=actualCorrectedShortLocalAffineRowsJan02 T cut sites r Tree Aσ.w direct Fargs
  let Dcopy:=fun h=>(actualExplicitCopiedInputQJan02 S.template V v cut Qcopy h).eval
  actualCorrectedShortAffineProfileJan02 Aσ Dcopy OG.selected localRows
    V (actualCorrectedProfileAxialFrameJan02 V (actualExplicitMasterRawShortRootJan02 p))
    χout (actualCOuterRadius CL dout r v) activeMaster Cargs.toList Fargs.toList z

theorem actualExplicitMasterRawShortClassRadialEnergyOneJan02(anchor:Key)(σ:Signature)
    (p:Rraw)(z:(actualExplicitGlobalMasterPhysicalChartJan02 anchor σ).used→ℝ)
    (hR:let Aσ:=actualExplicitGlobalMasterPhysicalChartJan02 anchor σ
        let P0:=actualExplicitMasterRawShortProfileBaseJan02 p
        let localRows:=actualCorrectedShortLocalAffineRowsJan02 T cut sites r Tree Aσ.w
          (actualExplicitMasterRawShortDirectRowsJan02 p)
          (actualCorrectedProfileFineArgsJan02 wMaster activeMaster P0)
        ActualExplicitMasterShortRadialEndpointReceiptJan02 literalI literalSeamAll
          P0 localRows (actualCorrectedProfileAxialFrameJan02 V (actualExplicitMasterRawShortRootJan02 p))):
    actualExplicitMasterRawShortClassRadialEnergyJan02 literalI literalSeamAll anchor σ p z 1=
      actualExplicitMasterRawShortClassEndpointEnergyJan02 anchor σ p z:=by
  classical
  let Aσ:=actualExplicitGlobalMasterPhysicalChartJan02 anchor σ
  let P0:=actualExplicitMasterRawShortProfileBaseJan02 p
  let direct:=actualExplicitMasterRawShortDirectRowsJan02 p
  let Fargs:=actualCorrectedProfileFineArgsJan02 wMaster activeMaster P0
  let Cargs:=actualCorrectedProfileCoarseArgsJan02 C.gaugeStep P0
  let localRows:=actualCorrectedShortLocalAffineRowsJan02 T cut sites r Tree Aσ.w direct Fargs
  let Dcopy:=fun h=>(actualExplicitCopiedInputQJan02 S.template V v cut Qcopy h).eval
  let Uan:=actualCorrectedShortAffineNativeFieldJan02 Aσ Dcopy OG.selected localRows UF Aσ.frozen z
  let ell:=actualCorrectedShortAffineCoordinateJan02 Aσ Dcopy OG.selected localRows z
  let g:=actualCorrectedProfileAxialFrameJan02 V (actualExplicitMasterRawShortRootJan02 p)
  have hcoarse:actualCorrectedRadialCoarseJan02 V g Cargs 1=V:=
    actualCorrectedRadialCoarseOneJan02 V g Cargs hR.coarseChart
  have hFine:actualCorrectedRadialFineJan02 Uan V C.gaugeStep.L P0.raw Fargs ell 1=Uan:=by
    apply actualCorrectedRadialFineOneNoFrozenJan02
    · rfl
    · exact hR.numericalNoFrozen
    · exact actualExplicitMasterRawNonargNoLocJan02 P0
  have hRows:=actualExplicitMasterRadialEndpointRowsNoFrozenJan02 anchor σ localRows
    (actualOldAnalyticMinQ432 G (centeredReplica (n:=N.val) C.gaugeStep.L V))
    hR.signedCopiedQ hR.selectedPotentialNoFrozen
  unfold actualExplicitMasterRawShortClassRadialEnergyJan02 actualExplicitMasterRawShortClassEndpointEnergyJan02
  dsimp only
  rw [hcoarse,hR.literalTable,hFine,hRows]
  simp only [actualCorrectedRadialShortCurrentJan02,actualCorrectedShortAffineCurrentJan02,one_mul]

/-- No derivative of the short branch is required if its actual
single endpoint profile is zero. On its nonzero branch use the
actual physical endpoint receipt and the two genuine Taylor zeros. -/
theorem actualExplicitMasterRawShortClassGradedOneJan02(anchor:Key)(σ:Signature)
    (p:Rraw)(χout:ℝ→ℝ)(CL:ℝ)(dout:ℕ)
    (z:(actualExplicitGlobalMasterPhysicalChartJan02 anchor σ).used→ℝ)
    (hR:actualExplicitMasterRawShortClassOuterJan02 anchor σ p χout CL dout z≠0→
      let Aσ:=actualExplicitGlobalMasterPhysicalChartJan02 anchor σ
      let P0:=actualExplicitMasterRawShortProfileBaseJan02 p
      let localRows:=actualCorrectedShortLocalAffineRowsJan02 T cut sites r Tree Aσ.w
        (actualExplicitMasterRawShortDirectRowsJan02 p)
        (actualCorrectedProfileFineArgsJan02 wMaster activeMaster P0)
      ActualExplicitMasterShortRadialEndpointReceiptJan02 literalI literalSeamAll
        P0 localRows (actualCorrectedProfileAxialFrameJan02 V (actualExplicitMasterRawShortRootJan02 p)))
    (h0:actualExplicitMasterRawShortClassOuterJan02 anchor σ p χout CL dout z≠0→
      actualOldShortTaylor432 (actualExplicitMasterRawShortClassRadialEnergyJan02 literalI literalSeamAll anchor σ p z) 0=0)
    (h1:actualExplicitMasterRawShortClassOuterJan02 anchor σ p χout CL dout z≠0→
      actualOldShortTaylor432 (actualExplicitMasterRawShortClassRadialEnergyJan02 literalI literalSeamAll anchor σ p z) 1=0):
    actualExplicitMasterRawShortClassGradedMayerJan02 literalI literalSeamAll anchor σ p χout CL dout z 1=
      actualExplicitMasterRawShortClassMayerJan02 anchor σ p χout CL dout z:=by
  let out:=actualExplicitMasterRawShortClassOuterJan02 anchor σ p χout CL dout z
  let f:=actualExplicitMasterRawShortClassRadialEnergyJan02 literalI literalSeamAll anchor σ p z
  change actualCorrectedRadialClassicalMayerJan02 f β out 1=
    if out=0 then 0 else Complex.exp (-β*(out:ℂ)*
      actualExplicitMasterRawShortClassEndpointEnergyJan02 anchor σ p z)-1
  by_cases ho:out=0
  · simp [actualCorrectedRadialClassicalMayerJan02,ho]
  · rw [actualCorrectedRadialClassicalMayerOneJan02 f β out (h0 ho) (h1 ho),
      actualExplicitMasterRawShortClassRadialEnergyOneJan02 literalI literalSeamAll anchor σ p z (hR ho)]

/-- Literal original selected MeanShort unprofiled endpoint. -/
def actualExplicitMasterMeanShortClassEndpointEnergyJan02(anchor:Key)(σ:Signature)
    (p:Rmean):ℂ:=
  let Aσ:=actualExplicitGlobalMasterPhysicalChartJan02 anchor σ
  let P0:=actualExplicitMasterMeanProfileBaseJan02 p
  let direct:=actualExplicitMasterMeanDirectRowsJan02 p
  let Fargs:=actualCorrectedProfileFineArgsJan02 wMaster activeMaster P0
  let localRows:=actualCorrectedShortLocalAffineRowsJan02 T cut sites r Tree Aσ.w direct Fargs
  let Dcopy:=fun h=>(actualExplicitCopiedInputQJan02 S.template V v cut Qcopy h).eval
  (actualOldAnalyticMeanEnergy432 OG.selected
    (actualCorrectedShortAffineMeanJan02 Aσ Dcopy OG.selected localRows) p.val.1 p.val.2:ℂ)

def actualExplicitMasterMeanShortClassOuterJan02(anchor:Key)(σ:Signature)
    (p:Rmean)(χout:ℝ→ℝ)(CL:ℝ)(dout:ℕ)
    (z:(actualExplicitGlobalMasterPhysicalChartJan02 anchor σ).used→ℝ):ℝ:=
  let Aσ:=actualExplicitGlobalMasterPhysicalChartJan02 anchor σ
  let P0:=actualExplicitMasterMeanProfileBaseJan02 p
  let direct:=actualExplicitMasterMeanDirectRowsJan02 p
  let Fargs:=actualCorrectedProfileFineArgsJan02 wMaster activeMaster P0
  let Cargs:=actualCorrectedProfileCoarseArgsJan02 C.gaugeStep P0
  let localRows:=actualCorrectedShortLocalAffineRowsJan02 T cut sites r Tree Aσ.w direct Fargs
  let Dcopy:=fun h=>(actualExplicitCopiedInputQJan02 S.template V v cut Qcopy h).eval
  actualCorrectedShortAffineProfileJan02 Aσ Dcopy OG.selected localRows
    V (actualCorrectedProfileAxialFrameJan02 V (actualExplicitMasterMeanRootJan02 p))
    χout (actualCOuterRadius CL dout r v) activeMaster Cargs.toList Fargs.toList z

theorem actualExplicitMasterMeanShortClassRadialEnergyOneJan02(anchor:Key)(σ:Signature)
    (p:Rmean)
    (hR:let Aσ:=actualExplicitGlobalMasterPhysicalChartJan02 anchor σ
        let P0:=actualExplicitMasterMeanProfileBaseJan02 p
        let localRows:=actualCorrectedShortLocalAffineRowsJan02 T cut sites r Tree Aσ.w
          (actualExplicitMasterMeanDirectRowsJan02 p)
          (actualCorrectedProfileFineArgsJan02 wMaster activeMaster P0)
        ActualExplicitMasterShortRadialEndpointReceiptJan02 literalI literalSeamAll
          P0 localRows (actualCorrectedProfileAxialFrameJan02 V (actualExplicitMasterMeanRootJan02 p))):
    actualExplicitMasterMeanShortClassRadialEnergyJan02 literalI literalSeamAll anchor σ p 1=
      actualExplicitMasterMeanShortClassEndpointEnergyJan02 anchor σ p:=by
  classical
  let Aσ:=actualExplicitGlobalMasterPhysicalChartJan02 anchor σ
  let P0:=actualExplicitMasterMeanProfileBaseJan02 p
  let direct:=actualExplicitMasterMeanDirectRowsJan02 p
  let Fargs:=actualCorrectedProfileFineArgsJan02 wMaster activeMaster P0
  let Cargs:=actualCorrectedProfileCoarseArgsJan02 C.gaugeStep P0
  let localRows:=actualCorrectedShortLocalAffineRowsJan02 T cut sites r Tree Aσ.w direct Fargs
  let g:=actualCorrectedProfileAxialFrameJan02 V (actualExplicitMasterMeanRootJan02 p)
  have hcoarse:actualCorrectedRadialCoarseJan02 V g Cargs 1=V:=
    actualCorrectedRadialCoarseOneJan02 V g Cargs hR.coarseChart
  have hRows:=actualExplicitMasterRadialEndpointRowsNoFrozenJan02 anchor σ localRows
    (actualOldAnalyticMinQ432 G (centeredReplica (n:=N.val) C.gaugeStep.L V))
    hR.signedCopiedQ hR.selectedPotentialNoFrozen
  unfold actualExplicitMasterMeanShortClassRadialEnergyJan02 actualExplicitMasterMeanShortClassEndpointEnergyJan02
  dsimp only
  rw [hcoarse,hR.literalTable,hRows]
  rfl

theorem actualExplicitMasterMeanShortClassGradedOneJan02(anchor:Key)(σ:Signature)
    (p:Rmean)(χout:ℝ→ℝ)(CL:ℝ)(dout:ℕ)
    (z:(actualExplicitGlobalMasterPhysicalChartJan02 anchor σ).used→ℝ)
    (hR:actualExplicitMasterMeanShortClassOuterJan02 anchor σ p χout CL dout z≠0→
      let Aσ:=actualExplicitGlobalMasterPhysicalChartJan02 anchor σ
      let P0:=actualExplicitMasterMeanProfileBaseJan02 p
      let localRows:=actualCorrectedShortLocalAffineRowsJan02 T cut sites r Tree Aσ.w
        (actualExplicitMasterMeanDirectRowsJan02 p)
        (actualCorrectedProfileFineArgsJan02 wMaster activeMaster P0)
      ActualExplicitMasterShortRadialEndpointReceiptJan02 literalI literalSeamAll
        P0 localRows (actualCorrectedProfileAxialFrameJan02 V (actualExplicitMasterMeanRootJan02 p)))
    (h0:actualExplicitMasterMeanShortClassOuterJan02 anchor σ p χout CL dout z≠0→
      actualOldShortTaylor432 (actualExplicitMasterMeanShortClassRadialEnergyJan02 literalI literalSeamAll anchor σ p) 0=0)
    (h1:actualExplicitMasterMeanShortClassOuterJan02 anchor σ p χout CL dout z≠0→
      actualOldShortTaylor432 (actualExplicitMasterMeanShortClassRadialEnergyJan02 literalI literalSeamAll anchor σ p) 1=0):
    actualExplicitMasterMeanShortClassGradedMayerJan02 literalI literalSeamAll anchor σ p χout CL dout z 1=
      actualExplicitMasterMeanShortClassMayerJan02 anchor σ p χout CL dout z:=by
  let out:=actualExplicitMasterMeanShortClassOuterJan02 anchor σ p χout CL dout z
  let f:=actualExplicitMasterMeanShortClassRadialEnergyJan02 literalI literalSeamAll anchor σ p
  change actualCorrectedRadialClassicalMayerJan02 f β out 1=
    if out=0 then 0 else Complex.exp (-β*(out:ℂ)*
      actualExplicitMasterMeanShortClassEndpointEnergyJan02 anchor σ p)-1
  by_cases ho:out=0
  · simp [actualCorrectedRadialClassicalMayerJan02,ho]
  · rw [actualCorrectedRadialClassicalMayerOneJan02 f β out (h0 ho) (h1 ho),
      actualExplicitMasterMeanShortClassRadialEnergyOneJan02 literalI literalSeamAll anchor σ p (hR ho)]
