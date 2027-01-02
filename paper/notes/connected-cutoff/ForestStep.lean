import ForestEnvelope
import OrbitEvolve
import YM.CF.Girt.Bridge

/-! # Native marked step for descend_reading

The input vector does not need to be a GramM density. The upstream
BaseL record discharges the background, ticket and size conditions.
-/
set_option synthInstance.maxSize 20000
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
variable {a b B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ e : ℝ}
variable (P : Grasp Y B δ) (G : Ratio (mid a B) (mid b B))
variable (T : RG.StepData (More (mid a B)) (More (mid b B)))
variable (A : Loom (mid a B)) (D : Loom (mid b B)) (q : Chi) (d : ℝ)
variable (Q : Op Slot) (β : ℝ) (M : Tulip.Male)
variable (v : Orbit (mid b B) → Phys (mid b B))

def forestStep (j : ℕ) : OrbitVector (mid a B) :=
  fun s => ∫ u, forestTransfer G T A D q d Q β M v j s u ∂city (mid b B)

theorem forestStep_stove (R : GramM (mid b B)) :
    forestStep G T A D q d Q R.beta R.J.M (denZ R P D) j = stove P A R D G T q d Q := rfl

theorem forestStep_preserves (h : G.count = L) (k : P.roundZ ≤ (mid a B).val)
    (g : ∀ (F : Forest (ratio G)) (Z : Pane (mid b B)) (s : Orbit (mid a B)),
      JointB G (seine G F q d Z (A s),A s) e)
    (he : e ≤ δ) (hd : 0 < δ) (hA : Measurable A) (hD : Measurable D)
    (hr : 0 < d ∧ 2*d < Next.SectorChange.firstRadius SU.group)
    (ht : ∃ (t : ℕ) (x w r : ℝ), Tax L (ticketT (Vault.Thread j) true) false true x w t r ∧
      t ≤ (mid a B).val ∧ δ ≤ r)
    (hp : T.IsKernel β SU.group) (hv : RG.Envelope v) :
    RG.Envelope (forestStep G T A D q d Q β M v j) ∧
      orbitValue (forestStep G T A D q d Q β M v j) = orbitValue v :=
  ⟨forestIntegral_envelope P G T A D q d Q β M v h k g he hd hA hD hr ht hv hp,
   forestIntegral_contraction P G T A D q d Q β M v h k g he hd hA hD hr ht hv hp⟩

theorem forestStep_base (R : GramM (mid b B)) (H : Girt.BaseL P G R A D q d)
    (hp : T.patch.Branches T.kernel SU.group) (hv : RG.Envelope v) :
    RG.Envelope (forestStep G T A D q d Q R.beta R.J.M v j) ∧
      orbitValue (forestStep G T A D q d Q R.beta R.J.M v j) = orbitValue v := by
  obtain ⟨x,r,t,hA,hD⟩ := H.cap
  exact forestStep_preserves P G T A D q d Q R.beta R.J.M v H.power H.size H.trial
    le_rfl H.pe hA.bill hD.bill H.legal H.wick (T.isKernel hp R.beta) hv

end
end Paper.Occupied
