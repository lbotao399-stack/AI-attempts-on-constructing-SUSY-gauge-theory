import ActualPortBufferedInitialSmearedMark432
import ActualBufferedMargin432
import YM.Extra.ITERATION_NO_LOSS.Geometry
/-! Same literal finite physical read roster of the original
smeared mark. A four-step physical plaquette visit stays within
actual original band padding, so the stated bound is independent
of lattice cardinality and applies to the whole ordered word. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Brace YM.CF.Buffered Finset
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}
theorem actualPortBufferedWordBandRoster432(i:Axis)(s:ℤ)(w:ℕ)
    (v:List (Site N×ActualPortFieldLight432))
    (h:∀x∈v,node x.1∈band N i s (w+4)):
    actualPortPhysicalWordReadFinset432 v⊆band N i s w:=by
  intro y hy
  have hr:y∈actualPortPhysicalWordReadRegion432 v:=by
    rw [actualPortPhysicalWordReadRegionFinset432]
    exact hy
  obtain ⟨x,hx,rho,sigma,hy⟩:=hr
  have hd:separation (node x.1) y≤4:=YM.Extra.Iteration.Shapes.visits_dist _ _ _ hy
  have hp:y∈halo 4 (band N i s (w+4)):=halo_spec.mpr ⟨node x.1,h x hx,hd⟩
  exact band_pad i s (le_rfl : w+4≤w+4) hp
end
end Paper
#print axioms Paper.actualPortBufferedWordBandRoster432
