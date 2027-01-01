import ActualPaperHardCutoffBoundaryLight432
import ActualPaperSmoothRoofIdentity432
namespace Paper
open YM YM.CF YM.CF.SU YM.CF.Cube YM.CF.Skye YM.RG YM.Lattice YM.Wilson YM.WilsonStartup MeasureTheory
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000
/-- Exact actual physical gauge/tag product measure: all stored face
cutoff-boundary events have zero measure, not the global all-good event.
The same raw tag law is retained. -/
theorem actualPaperNativeOrbitBoundary432(n:Side)(t:ℝ)(ht:t^2<2):
    ∀ᵐ V:Orbit n ∂((YM.Wilson.prior SU.group (More n)).prod (depot n)),
      ∀p:Cell (More n),SU.group.chord (faceValue V.1 p)≠t:=by
  have hn:1<(More n).val:=by
    change 1<n.val*2
    have hn:1≤n.val:=n.property
    exact (show (1:ℕ)<2 by decide).trans_le
      (by simpa using Nat.mul_le_mul_right 2 hn)
  have hg(p:Cell (More n)):∀ᵐ U ∂YM.Wilson.prior SU.group (More n),SU.group.chord (faceValue U p)≠t:=by
    rw [ae_iff]
    simpa using actualPaperFaceChordBoundaryNull432 hn p t ht
  have h:=ae_all_iff.mpr hg
  exact (MeasureTheory.Measure.quasiMeasurePreserving_fst (μ:=YM.Wilson.prior SU.group (More n)) (ν:=depot n)).ae h
end
end Paper
#print axioms Paper.actualPaperNativeOrbitBoundary432
