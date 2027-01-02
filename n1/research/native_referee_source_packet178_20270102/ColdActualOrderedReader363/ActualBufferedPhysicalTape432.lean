import ActualBufferedOriginalCellTower432
import ActualBufferedMargin432
/-! The actual original physical tower and literal advanceMark
recursion, preserving BOTH half-plane buffer and arbitrary parity.
All stage source values are one installed original tower; legal
guard/branch/LoomLaw/history premises remain explicit. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Buffered YM.CF.Buffered.Advance YM.CF.Vale YM.Lattice YM.RG YM.Push.SectorMeasure MeasureTheory Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1600000
variable {m B L:Side}{j:ℕ}{ho:Odd L.val}
local notation "ℒ"=>Vale.cell m B L
local notation "𝐺"=>Vale.apt m B L
def actualBufferedPlaneAt432(s:ℤ)(L:Side)(k:ℕ):ℤ:=(L.val:ℤ)^k*s
theorem actualBufferedPlaneStep432(s:ℤ)(L:Side)(k:ℕ):
    (L.val:ℤ)*actualBufferedPlaneAt432 s L k=actualBufferedPlaneAt432 s L (k+1):=by
  simp [actualBufferedPlaneAt432,pow_succ',mul_assoc]
variable (X:∀k,GramM (Vale.cell m B L k))(R:∀k,Loom (Vale.cell m B L k))(q:Chi)(d:ℝ)
variable (Q:ℕ→Op SU.Slot)(A:∀k,StepData (More (Vale.cell m B L k)) (More (Vale.cell m B L (k+1))))
def actualBufferedNextMark432(k:ℕ)(f:Mark (ℒ k)):Mark (ℒ (k+1)):=
  pushMark (𝐺 k) (A k) j (Q k) (X (k+1)).J.M ho q d (X (k+1)).beta (R k) f
def actualBufferedAdvanceMark432(f:Mark (ℒ 0)) (k:ℕ):Mark (ℒ k):=match k with
  | 0=>f
  | k+1=>actualBufferedNextMark432 (j:=j) (ho:=ho) X R q d Q A k
    (actualBufferedAdvanceMark432 f k)
theorem actualBufferedTapeSupport432(s:ℤ)(i:Axis){D J w U n:ℕ}
    (hv:Stencil.LaurentRadius j L D)(hL:3≤L.val)(hm:Margin L D w J U)
    (hd:0<d)(hd':2*d<Next.SectorChange.firstRadius SU.group)
    (hbranch:∀k<n,(A k).patch.Branches (A k).kernel SU.group)
    (halign:∀k<n,(A k).ratio=ratio (𝐺 k))(hrad:∀k<n,(A k).patch.J=J)
    (hmeas:∀k<n,Measurable (R k))(hlaw:∀k<n,LoomLaw (R k) w)
    {f:Mark (ℒ 0)}{b:Bool}(hf:AtSupport b (band (ℒ 0) i s U) f)(k:ℕ)(hk:k≤n):
    AtSupport b (band (ℒ k) i (actualBufferedPlaneAt432 s L k) U)
      (actualBufferedAdvanceMark432 (j:=j) (ho:=ho) X R q d Q A f k):=by
  induction k with
  | zero=>simpa only [actualBufferedAdvanceMark432,actualBufferedPlaneAt432,pow_zero,one_mul] using hf
  | succ k ih=>
    have hkn:k<n:=by omega
    specialize ih hkn.le
    have hS:=surround (𝐺 k) (A k) j (Q k) (X (k+1)).J.M ho q d (X (k+1)).beta (R k)
      hv (hmeas k hkn) (hbranch k hkn) hd hd' _ ih (hlaw k hkn) (halign k hkn)
    rw [hrad k hkn] at hS
    rw [←actualBufferedPlaneStep432 s L]
    exact hS.mono (margin_band i _ hm (𝐺 k) rfl hL)
end
end Paper
#print axioms Paper.actualBufferedTapeSupport432
