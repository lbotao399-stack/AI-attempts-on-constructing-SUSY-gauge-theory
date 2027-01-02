import ActualBufferedPhysicalTape432
import ActualBufferedTapeOppositeBand432
/-! One literal whole terminal physical observable built from the
same initial old mark and actual fine draw chain. The actual final
opposite plane is the final half-period and support follows
original Margin; mark's source is exactly advanceMark, not a
free target observable supplied to a positivity theorem. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Rush YM.CF.Phase YM.CF.Buffered YM.CF.Buffered.Advance YM.CF.Vale YM.CF.Vault YM.Lattice YM.RG YM.Push.SectorMeasure Matrix Finset MeasureTheory
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1400000
variable {m B L:Side}{j:ℕ}{ho:Odd L.val}
local notation "ℒ"=>Vale.cell m B L
local notation "𝐺"=>Vale.apt m B L
variable (X:∀k,GramM (Vale.cell m B L k))(R:∀k,Loom (Vale.cell m B L k))(q:Chi)(d:ℝ)
variable (Q:ℕ→Op SU.Slot)(A:∀k,StepData (More (Vale.cell m B L k)) (More (Vale.cell m B L (k+1))))
theorem actualBufferedTapeOppositeSupport432{D J w U n:ℕ}
    (hv:Stencil.LaurentRadius j L D)(hL:3≤L.val)(hm:Margin L D w J U)
    (hd:0<d)(hd':2*d<Next.SectorChange.firstRadius SU.group)
    (hbranch:∀k<n,(A k).patch.Branches (A k).kernel SU.group)
    (halign:∀k<n,(A k).ratio=ratio (𝐺 k))(hrad:∀k<n,(A k).patch.J=J)
    (hmeas:∀k<n,Measurable (R k))(hlaw:∀k<n,LoomLaw (R k) w)
    {f:Mark (ℒ 0)}{b:Bool}(hf:AtSupport b (band (ℒ 0) 3 ((ℒ 0).val:ℤ) U) f)
    (k:ℕ)(hk:k≤n):
    AtSupport b (band (ℒ k) 3 ((ℒ k).val:ℤ) U)
      (actualBufferedAdvanceMark432 (j:=j) (ho:=ho) X R q d Q A f k):=by
  have h:=actualBufferedTapeSupport432 (j:=j) (ho:=ho) X R q d Q A
    ((ℒ 0).val:ℤ) 3 hv hL hm hd hd' hbranch halign hrad hmeas hlaw hf k hk
  rw [actualBufferedTapeOppositePlane432] at h
  exact h
end
end Paper
#print axioms Paper.actualBufferedTapeOppositeSupport432
