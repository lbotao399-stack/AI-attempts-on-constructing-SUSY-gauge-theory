import ActualPortAuxGeneralLocalOrdinary432
/-! The genuine separated physical contact transfer also allows a
literal scalar at each source site, needed for the additive mass
rescaling of the original corrected bilinear. Same single physical
charge contact and fixed reference, no duplicated subtraction. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 1400000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]
abbrev ActualPortLocalConstCoeff432:=ℂ×ActualPortLocalPolyCoeff432
def actualPortAuxConstRaw432(x:Site N)(D:ActualPortLocalConstCoeff432):AuxG432 N:=
  D.1 • 1+actualPortAuxGeneralRawLocal432 x D.2
def actualPortAuxConstCorrected432(x:Site N)(D:ActualPortLocalConstCoeff432):AuxG432 N:=
  D.1 • 1+actualPortAuxGeneralCorrectedLocal432 x D.2
def actualPortGeneralConstPre432(x:Site N)(D:ActualPortLocalConstCoeff432):actualPortGrass432 (AuxTx432 N):=
  D.1 • 1+actualPortGeneralPreSigmaLocal432 x D.2
def actualPortGeneralConstOrdinary432(x:Site N)(D:ActualPortLocalConstCoeff432):actualPortGrass432 (AuxTx432 N):=
  D.1 • 1+actualPortGeneralOrdinaryLocal432 x D.2

theorem actualPortAuxConstLocalReplace432(B:Op (AuxTx432 N))
    (hparts:actualPortAuxIBPNativeCore432 (actualPortAuxPhysicalCharge432 N) B)
    (x:Site N)(D:ActualPortLocalConstCoeff432)(L R:AuxG432 N)
    (hL:L∈actualPortAuxAwaySpanNative432 x)(hR:R∈actualPortAuxAwaySpanNative432 x):
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      (L*actualPortAuxConstRaw432 x D*R)=
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      (L*actualPortAuxConstCorrected432 x D*R):=by
  have h:=actualPortAuxGeneralLocalReplace432 B hparts x D.2 L R hL hR
  unfold actualPortAuxEvalNativeCore432 at h
  unfold actualPortAuxConstRaw432 actualPortAuxConstCorrected432 actualPortAuxEvalNativeCore432
  simp only [mul_add,add_mul,map_add]
  rw [h]

theorem actualPortAuxConstLocalAway432(x y:Site N)(h:x≠y)(D:ActualPortLocalConstCoeff432):
    actualPortAuxConstRaw432 y D∈actualPortAuxAwaySpanNative432 x∧
      actualPortAuxConstCorrected432 y D∈actualPortAuxAwaySpanNative432 x:=by
  obtain ⟨h1,h2⟩:=actualPortAuxGeneralLocalAway432 x y h D.2
  exact ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ (actualPortAuxAwayOneNative432 x)) h1,
    Submodule.add_mem _ (Submodule.smul_mem _ _ (actualPortAuxAwayOneNative432 x)) h2⟩

theorem actualPortAuxConstWholeSeparated432(B:Op (AuxTx432 N))
    (w:List (Site N×ActualPortLocalConstCoeff432))(hw:(w.map Prod.fst).Nodup):
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      ((w.map fun e=>actualPortAuxConstRaw432 e.1 e.2).prod)=
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      ((w.map fun e=>actualPortAuxConstCorrected432 e.1 e.2).prod):=by
  let f:Site N×ActualPortLocalConstCoeff432→Site N×AuxG432 N×AuxG432 N:=fun e=>
    (e.1,actualPortAuxConstRaw432 e.1 e.2,actualPortAuxConstCorrected432 e.1 e.2)
  have hn:((w.map f).map Prod.fst).Nodup:=by simpa [List.map_map,f,Function.comp_def] using hw
  have hl:∀e∈w.map f,∀L R:AuxG432 N,L∈actualPortAuxAwaySpanNative432 e.1→
      R∈actualPortAuxAwaySpanNative432 e.1→
      actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B (L*e.2.1*R)=
      actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B (L*e.2.2*R):=by
    intro e he;obtain ⟨g,hg,rfl⟩:=List.mem_map.mp he
    exact actualPortAuxConstLocalReplace432 B (actualPortAuxPhysicalIBPComplete432 B) g.1 g.2
  have hc:∀e∈w.map f,∀g∈w.map f,e.1≠g.1→
      g.2.1∈actualPortAuxAwaySpanNative432 e.1∧g.2.2∈actualPortAuxAwaySpanNative432 e.1:=by
    intro e he g hg hne
    obtain ⟨e',he',rfl⟩:=List.mem_map.mp he
    obtain ⟨g',hg',rfl⟩:=List.mem_map.mp hg
    exact actualPortAuxConstLocalAway432 e'.1 g'.1 hne g'.2
  have h:=actualPortAuxWholeSeparatedNative432 (actualPortAuxPhysicalCharge432 N) B (w.map f) hn hl hc 1
    (fun e _=>actualPortAuxAwayOneNative432 e.1)
  simpa [actualPortAuxRawProductNative432,actualPortAuxCorrectedProductNative432,List.map_map,f,Function.comp_def] using h

theorem actualPortGeneralConstPreShearWord432(w:List (Site N×ActualPortLocalConstCoeff432)):
    actualPortAuxFullShearAlg432 (actualPortAuxFirstAlg432
      ((w.map fun e=>actualPortGeneralConstPre432 e.1 e.2).prod))=
      (w.map fun e=>actualPortAuxConstRaw432 e.1 e.2).prod:=by
  have h:actualPortAuxFirstAlg432 (n:=AuxTx432 N)=ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=AuxTx432 N)):=rfl
  rw [h]
  induction w with
  | nil=>simp
  | cons e w ih=>
    simp only [actualPortGeneralConstPre432,actualPortAuxConstRaw432] at ih
    simp only [List.map_cons,List.prod_cons,map_mul,actualPortGeneralConstPre432,actualPortAuxConstRaw432,
      map_add,map_smul,map_one,actualPortGeneralPreShearLocal432,ih]

theorem actualPortGeneralConstOrdinaryWord432(w:List (Site N×ActualPortLocalConstCoeff432)):
    ExteriorAlgebra.map (actualPortLambdaLinear432 (n:=AuxTx432 N))
      ((w.map fun e=>actualPortGeneralConstOrdinary432 e.1 e.2).prod)=
      (w.map fun e=>actualPortAuxConstCorrected432 e.1 e.2).prod:=by
  induction w with
  | nil=>simp
  | cons e w ih=>
    simp only [actualPortGeneralConstOrdinary432,actualPortAuxConstCorrected432] at ih
    simp only [List.map_cons,List.prod_cons,map_mul,actualPortGeneralConstOrdinary432,
      actualPortAuxConstCorrected432,map_add,map_smul,map_one,actualPortGeneralOrdinaryLambdaLocal432,ih]

theorem actualPortGeneralConstPhysicalOrdinarySeparated432:
    ∃ρ:ℂ,ρ≠0 ∧ ∀(B:Op (AuxTx432 N))(w:List (Site N×ActualPortLocalConstCoeff432)),(w.map Prod.fst).Nodup→
      actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxPreKernel432 (actualPortAuxPhysicalCharge432 N) B)*
        actualPortAuxFirstAlg432 ((w.map fun e=>actualPortGeneralConstPre432 e.1 e.2).prod))=
      ρ*actualPortBerezinLight432 (actualPortGrassGaussian432 B*
        ((w.map fun e=>actualPortGeneralConstOrdinary432 e.1 e.2).prod)):=by
  refine ⟨actualPortAuxBzPair432 (actualPortAuxTop432 (n:=AuxTx432 N)) actualPortAuxTop432 *
    actualPortBerezinLight432 (actualPortGrassGaussian432 (-actualPortAuxPhysicalCharge432 N)),
    mul_ne_zero actualPortAuxBzBlockTopNonzero432 actualPortAuxNegativePhysicalReference432,?_⟩
  intro B w hw
  rw [actualPortAuxFullShearIntegral432,actualPortGeneralConstPreShearWord432,
    actualPortAuxConstWholeSeparated432 B w hw,←actualPortGeneralConstOrdinaryWord432]
  unfold actualPortAuxEvalNativeCore432
  rw [←actualPortAuxBlockSecondLinLiteral432]
  change actualPortBerezinLight432 (actualPortGrassGaussian432
    (fromBlocks (-actualPortAuxPhysicalCharge432 N) 0 0 B)*
    actualPortAuxSecondAlg432 ((w.map fun e=>actualPortGeneralConstOrdinary432 e.1 e.2).prod))=_
  exact actualPortAuxBlockSecondIntegral432 _ _ _
end
end Paper
#print axioms Paper.actualPortAuxConstLocalReplace432
#print axioms Paper.actualPortAuxConstWholeSeparated432
#print axioms Paper.actualPortGeneralConstPhysicalOrdinarySeparated432
