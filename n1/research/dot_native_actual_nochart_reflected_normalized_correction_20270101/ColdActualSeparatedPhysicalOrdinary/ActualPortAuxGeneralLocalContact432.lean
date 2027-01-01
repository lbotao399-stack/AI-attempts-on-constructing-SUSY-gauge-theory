import ActualPortAuxGeneralLocalReplace432
/-! General local linear/quadratic sigma field coefficients, as needed
for the explicit reflected source. The exact physical charge contact is
C_{qp} for every quadratic coefficient, not an assumed repeated -6.
One common auxiliary Gaussian and separated sites only. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]

theorem actualPortAuxGeneralLocalAway432(x y:Site N)(h:x≠y)(D:ActualPortLocalPolyCoeff432):
    actualPortAuxGeneralRawLocal432 y D∈actualPortAuxAwaySpanNative432 x ∧
      actualPortAuxGeneralCorrectedLocal432 y D∈actualPortAuxAwaySpanNative432 x:=by
  constructor
  · unfold actualPortAuxGeneralRawLocal432
    apply Submodule.add_mem
    · exact Submodule.sum_mem _ fun p _=>Submodule.smul_mem _ _ (actualPortAuxSigmaAwayNative432 x y h p.1 p.2)
    · exact Submodule.sum_mem _ fun p _=>Submodule.sum_mem _ fun q _=>Submodule.smul_mem _ _
        (actualPortAuxAwayMulNative432 x _ _ (actualPortAuxSigmaAwayNative432 x y h p.1 p.2) (actualPortAuxSigmaAwayNative432 x y h q.1 q.2))
  · unfold actualPortAuxGeneralCorrectedLocal432
    apply Submodule.add_mem
    · exact Submodule.sum_mem _ fun p _=>Submodule.smul_mem _ _ (actualPortAuxGenAwayNative432 x y h p.1 p.2).2
    · exact Submodule.sum_mem _ fun p _=>Submodule.sum_mem _ fun q _=>Submodule.smul_mem _ _
        (Submodule.add_mem _
          (actualPortAuxAwayMulNative432 x _ _ (actualPortAuxGenAwayNative432 x y h p.1 p.2).2 (actualPortAuxGenAwayNative432 x y h q.1 q.2).2)
          (Submodule.smul_mem _ _ (actualPortAuxAwayOneNative432 x)))

theorem actualPortAuxGeneralWholeSeparated432(B:Op (AuxTx432 N))
    (hparts:actualPortAuxIBPNativeCore432 (actualPortAuxPhysicalCharge432 N) B)
    (w:List (Site N×ActualPortLocalPolyCoeff432))(hw:(w.map Prod.fst).Nodup):
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      ((w.map fun e=>actualPortAuxGeneralRawLocal432 e.1 e.2).prod)=
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      ((w.map fun e=>actualPortAuxGeneralCorrectedLocal432 e.1 e.2).prod):=by
  let f : Site N×ActualPortLocalPolyCoeff432→Site N×AuxG432 N×AuxG432 N := fun e=>
    (e.1,actualPortAuxGeneralRawLocal432 e.1 e.2,actualPortAuxGeneralCorrectedLocal432 e.1 e.2)
  have hn:((w.map f).map Prod.fst).Nodup:=by simpa [List.map_map,f,Function.comp_def] using hw
  have hl:∀ e∈w.map f,∀ L R:AuxG432 N,
      L∈actualPortAuxAwaySpanNative432 e.1→R∈actualPortAuxAwaySpanNative432 e.1→
      actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B (L*e.2.1*R)=
      actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B (L*e.2.2*R):=by
    intro e he;obtain ⟨g,hg,rfl⟩:=List.mem_map.mp he
    exact actualPortAuxGeneralLocalReplace432 B hparts g.1 g.2
  have hc:∀ e∈w.map f,∀ g∈w.map f,e.1≠g.1→
      g.2.1∈actualPortAuxAwaySpanNative432 e.1 ∧ g.2.2∈actualPortAuxAwaySpanNative432 e.1:=by
    intro e he g hg hne
    obtain ⟨e',he',rfl⟩:=List.mem_map.mp he
    obtain ⟨g',hg',rfl⟩:=List.mem_map.mp hg
    exact actualPortAuxGeneralLocalAway432 e'.1 g'.1 hne g'.2
  have h:=actualPortAuxWholeSeparatedNative432 (actualPortAuxPhysicalCharge432 N) B (w.map f) hn hl hc 1
    (fun e _=>actualPortAuxAwayOneNative432 e.1)
  simpa [actualPortAuxRawProductNative432,actualPortAuxCorrectedProductNative432,List.map_map,f,Function.comp_def] using h
end
end Paper
#print axioms Paper.actualPortAuxGeneralLocalAway432
#print axioms Paper.actualPortAuxGeneralWholeSeparated432
