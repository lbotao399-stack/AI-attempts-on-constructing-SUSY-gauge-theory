import ActualBufferedPhysicalTape432
import ActualBufferedPhysicalTapeRead432
import ActualBufferedAESameDrawRelay432
/-! Actual original AE finite whole-mark normalized tape on the
same actual original Vale.cell/apt, exact same draw at each step.
No strong all-orbit RelayZ; the true original stage K/ht/hOut
and literal eligibility are explicit. -/
namespace Paper
open YM YM.Tree YM.CF.Dial YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Buffered YM.CF.Buffered.Advance YM.CF.Vale YM.CF.Vault YM.Lattice YM.RG YM.Push.SectorMeasure MeasureTheory Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1900000
variable {m B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
local notation "ℒ"=>Vale.cell m B L
local notation "𝐺"=>Vale.apt m B L
variable (P:Grasp Y B e)(X:∀k,GramM (Vale.cell m B L k))(R:∀k,Loom (Vale.cell m B L k))(q:Chi)(d:ℝ)
variable (Q:ℕ→Op SU.Slot)(A:∀k,StepData (More (Vale.cell m B L k)) (More (Vale.cell m B L (k+1))))
theorem actualBufferedAETapeNormalizedRead432_eq{D w n:ℕ}
    (hv:Stencil.LaurentRadius j L D)
    (hd:0<d)(hd':2*d<Next.SectorChange.firstRadius SU.group)
    (hbranch:∀k<n,(A k).patch.Branches (A k).kernel SU.group)
    (halign:∀k<n,(A k).ratio=ratio (𝐺 k))
    (hmeas:∀k<n,Measurable (R k))(hlaw:∀k<n,LoomLaw (R k) w)
    (hQ:∀k<n,star (Q k)=Q k)(he:0<e)
    (hP:∀k<n,P.roundZ≤(ℒ k).val)
    (hTrial:∀k<n,∀(F:Forest (ratio (𝐺 k)))(V:Orbit (ℒ k))(W:Orbit (ℒ (k+1))),
      JointB (𝐺 k) (seine (𝐺 k) F q d (R (k+1) W) (R k V),R k V) e)
    (hKernel:∀k<n,(A k).IsKernel (X (k+1)).beta SU.group)
    (ht:∀k<n,Integrable (fun z:Orbit (ℒ k)×Orbit (ℒ (k+1))=>
      integrated P (R k) (X (k+1)) (R (k+1)) (𝐺 k) (A k) q d (Q k) z.1 z.2)
      ((city (ℒ k)).prod (city (ℒ (k+1)))))
    (hOut:∀k<n,∀ᵐV:Orbit (ℒ k)∂city (ℒ k),
        Scree.stove P (R k) (X (k+1)) (R (k+1)) (𝐺 k) (A k) q d (Q k) V=denZ (X k) P (R k) V)
    (hBeam:∀k<n,∀V:Orbit (ℒ k),∀W:Orbit (ℒ (k+1)),
      inner ℂ (mateK (ℒ k)) (integrated P (R k) (X (k+1)) (R (k+1)) (𝐺 k) (A k) q d (Q k) V W)=
        (A k).density (X (k+1)).beta W.1 V.1 • inner ℂ (mateK (ℒ (k+1))) (denZ (X (k+1)) P (R (k+1)) W))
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
    exact actualBufferedAESameDrawRelay432 (hKernel k hkn) (ht k hkn) (hOut k hkn) (hBeam k hkn)
      (hQ k hkn) ho rfl (hP k hkn) he (hTrial k hkn) hv (hmeas k hkn) (hbranch k hkn) hd hd' _ hh
end
end Paper
#print axioms Paper.actualBufferedAETapeNormalizedRead432_eq
