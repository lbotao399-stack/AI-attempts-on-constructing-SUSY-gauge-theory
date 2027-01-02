import ActualBufferedPhysicalTape432
import ActualBufferedSameDrawRelay432
/-! Exact finite marked/empty denominator history for the SAME
literal original advanceMark from the physical initial mark. All
per-rung actual RelayZ and support witnesses explicit; no abstract
hRead supplier or independent marked hIntegral. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Buffered YM.CF.Buffered.Advance YM.CF.Vale YM.CF.Vault YM.Lattice YM.RG YM.Push.SectorMeasure MeasureTheory Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1900000
variable {m B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
local notation "ℒ"=>Vale.cell m B L
local notation "𝐺"=>Vale.apt m B L
variable (P:Grasp Y B e)(X:∀k,GramM (Vale.cell m B L k))(R:∀k,Loom (Vale.cell m B L k))(q:Chi)(d:ℝ)
variable (Q:ℕ→Op SU.Slot)(A:∀k,StepData (More (Vale.cell m B L k)) (More (Vale.cell m B L (k+1))))
def actualBufferedTapeNormalizedRead432(k:ℕ)(f:Mark (ℒ 0)):ℂ:=
  actualPaperNativeOriginalLinearMarked432 (X k) P (R k)
    (fun V=>actualBufferedNativeLetterRead432 (ℒ k)
      (actualBufferedAdvanceMark432 (j:=j) (ho:=ho) X R q d Q A f k (drawn (R k) V)))/
    partitionZ (X k) P (R k)
theorem actualBufferedTapeUnivSupport432{D w n:ℕ}
    (hv:Stencil.LaurentRadius j L D)(hd:0<d)(hd':2*d<Next.SectorChange.firstRadius SU.group)
    (hbranch:∀k<n,(A k).patch.Branches (A k).kernel SU.group)
    (halign:∀k<n,(A k).ratio=ratio (𝐺 k))
    (hmeas:∀k<n,Measurable (R k))(hlaw:∀k<n,LoomLaw (R k) w)
    {f:Mark (ℒ 0)}{b:Bool}(hf:AtSupport b univ f)(k:ℕ)(hk:k≤n):
    AtSupport b univ (actualBufferedAdvanceMark432 (j:=j) (ho:=ho) X R q d Q A f k):=by
  induction k with
  | zero=>exact hf
  | succ k ih=>
    have hkn:k<n:=by omega
    specialize ih hkn.le
    have hS:=surround (𝐺 k) (A k) j (Q k) (X (k+1)).J.M ho q d (X (k+1)).beta (R k)
      hv (hmeas k hkn) (hbranch k hkn) hd hd' _ ih (hlaw k hkn) (halign k hkn)
    exact hS.mono (subset_univ _)
theorem actualBufferedTapeNormalizedRead432_eq{D w n:ℕ}
    (hv:Stencil.LaurentRadius j L D)
    (hd:0<d)(hd':2*d<Next.SectorChange.firstRadius SU.group)
    (hbranch:∀k<n,(A k).patch.Branches (A k).kernel SU.group)
    (halign:∀k<n,(A k).ratio=ratio (𝐺 k))
    (hmeas:∀k<n,Measurable (R k))(hlaw:∀k<n,LoomLaw (R k) w)
    (hQ:∀k<n,star (Q k)=Q k)
    (hRelay:∀k<n,RelayZ (X k) P (R k) (X (k+1)) (R (k+1)) (𝐺 k) (A k) q d (Q k))
    {f:Mark (ℒ 0)}{b:Bool}(hf:AtSupport b univ f)(k:ℕ)(hk:k≤n):
    actualBufferedTapeNormalizedRead432 P X R q d Q A 0 f=
      actualBufferedTapeNormalizedRead432 P X R q d Q A k f:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have hkn:k<n:=by omega
    rw [ih hkn.le]
    have hh:=actualBufferedTapeUnivSupport432 (j:=j) (ho:=ho) X R q d Q A hv hd hd'
      hbranch halign hmeas hlaw hf k hkn.le
    unfold actualBufferedTapeNormalizedRead432
    rw [actualBufferedAdvanceMark432,actualBufferedNextMark432]
    exact actualBufferedSameDrawRelay432 (hRelay k hkn) (hQ k hkn) hv (hmeas k hkn)
      (hbranch k hkn) hd hd' _ hh

end
end Paper
#print axioms Paper.actualBufferedTapeNormalizedRead432_eq
