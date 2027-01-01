import ActualPaperPlaquetteTraceHaarNullLight432
namespace Paper
open YM YM.Lattice MeasureTheory Set
noncomputable section
set_option maxHeartbeats 500000
theorem actualPaperStepNonzero432 {N:ℕ+}(hN:1<N.val)(j:Axis):
    step j ≠ (0:Site N) :=by
  letI : Fact (1<N.val):=⟨hN⟩
  intro h
  have h1:=congrFun h j
  simpa [step] using h1

theorem actualPaperFaceChordBoundaryNull432 {N:ℕ+}(hN:1<N.val)
    (p:Face (ZMod N.val))(t:ℝ)(ht:t^2<2):
    YM.Wilson.prior YM.CF.SU.group N
      {U:YM.Wilson.Config YM.CF.SU.group N| YM.CF.SU.group.chord (faceValue U p)=t}=0:=by
  have hτ:2-t^2≠0:=by linarith
  apply measure_mono_null _ (actualPaperFaceTraceNull432 p (actualPaperStepNonzero432 hN _) _ hτ)
  intro U h
  simp only [Set.mem_setOf_eq] at *
  have hp:=YM.CF.SU.group.chord_price (faceValue U p)
  rw [h] at hp
  unfold Gauge.price Gauge.repDim at hp
  change t^2=2*(1-(YM.CF.SU.fund (faceValue U p)).trace.re/2) at hp
  linarith
/-- Exact hard cutoff has a strict representative a.e. under the same
    gauge prior, provided UV cutoff t²<2 and period>1. -/
theorem actualPaperHardCutoffStrictAE432 {N:ℕ+}(hN:1<N.val)(t:ℝ)(ht:t^2<2):
    ∀ᵐ U ∂YM.Wilson.prior YM.CF.SU.group N,
      (∀ p:Face (ZMod N.val), YM.CF.SU.group.chord (faceValue U p)≤t) ↔
      ∀ p:Face (ZMod N.val),YM.CF.SU.group.chord (faceValue U p)<t :=by
  have h (p:Face (ZMod N.val)) : ∀ᵐ U ∂YM.Wilson.prior YM.CF.SU.group N,
      YM.CF.SU.group.chord (faceValue U p)≠t:=by
    rw [ae_iff]
    simpa using actualPaperFaceChordBoundaryNull432 hN p t ht
  filter_upwards [ae_all_iff.mpr h] with U hU
  exact ⟨fun le p=>lt_of_le_of_ne (le p) (hU p),fun lt p=>(lt p).le⟩
end
end Paper
#print axioms Paper.actualPaperStepNonzero432
#print axioms Paper.actualPaperFaceChordBoundaryNull432
#print axioms Paper.actualPaperHardCutoffStrictAE432
