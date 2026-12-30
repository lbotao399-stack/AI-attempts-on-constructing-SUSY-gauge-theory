import ActualRootTreeHaar

/-! Exact held-coarse conditional Haar integration of the actual
root-fixed invariant read. Tree measure has probability mass one. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory
open scoped BigOperators
variable (N : ℕ+)

set_option maxHeartbeats 200000

/-- Exact fixed V conditional integral on the physical fibre for a
root-fixed-invariant scalar read. This is used for the full true
Wilson-weighted joint gauge coefficient and Berezin read below.
No gauge invariance under a field-dependent change of measure is assumed:
the ONLY measure transport used is the proved triangular free-link shear. -/
theorem actual_treeSlice_read (V : Paper.GaugeField N)
    (q : Paper.GaugeField (N*2)→ℂ)
    (hq : ∀ T U, q (Paper.gaugeTransform (treeFrame N T) U)=q U) :
    (∫ R,q (restore N R V) ∂rMeasure N) =
      ∫ F,q (treeSlice N F V) ∂freeMeasure N := by
  let μ := (treeMeasure N).prod (freeMeasure N)
  let f : RField N→ℂ := fun R=>q (restore N R V)
  let h : TreeField N×FreeField N→ℂ := fun p=>q (treeSlice N p.2 V)
  calc
    (∫ R,q (restore N R V) ∂rMeasure N) =
        ∫ p,f ((splitTree N).symm p) ∂μ :=
      (((splitTree_preserving N).symm (splitTree N)).integral_comp' f).symm
    _ = ∫ p,h (treeShear N p) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro p
      change q (restore N (joinTree N p.1 p.2) V)=q (treeSlice N (freeRotate N p.1 p.2) V)
      exact (hq p.1 _).symm.trans (congrArg q (actual_treeSlice_gauge N p.1 p.2 V))
    _ = ∫ p,h p ∂μ := (treeShear_preserving N).integral_comp' h
    _ = ∫ F,q (treeSlice N F V) ∂freeMeasure N := by
      change (∫ p,q (treeSlice N p.2 V) ∂(treeMeasure N).prod (freeMeasure N))=_
      simpa [measureReal_def] using (integral_fun_snd (μ:=treeMeasure N) (ν:=freeMeasure N)
        (fun F : FreeField N=>q (treeSlice N F V)))

end
end Step17Source.Occupied.HardTwo
