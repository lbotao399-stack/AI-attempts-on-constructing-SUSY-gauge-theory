import ForestStep
import YM.CF.Vale.Spur

/-! # The mesh transfer with the actual Gold operator and fine gluino

The three control clauses below are precisely the projections of
RocketV in a CanCape. No running density, bound on the normalization
matrix, positivity assumption on beta, or Ward record is needed.
-/
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
open YM.CF.Vale YM.CF.Vale.Grace
variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {m N B : Side} {U : Grasp V.U B δ} {W : GivenX V U}
    (J : Robes N V W) (q : Chi) (S : ∀ i, Loom (cell m B R.L i))
    {k : ℕ} (X : V.L.Last U W.C m k)

def meshStep (i : ℕ) (β : ℝ) (Q : Op Slot)
    (v : OrbitVector (cell m B R.L (i+1))) : OrbitVector (cell m B R.L i) :=
  forestStep (apt m B R.L i) (V.L.op (k-1-i) (kint m B R.L i)) (S i) (S (i+1)) q J.d
    Q β (X.Q (i+1)).M v K.j

variable (hroof : ∀ i, Roof _ J.k J.roomX J.n (S i))
    (hsize : ∀ i, J.h ≤ (cell m B R.L i).val)
    (hpose : ∀ i, ∀ (F : Forest (ratio (apt m B R.L i)))
      (Z : Pane (cell m B R.L (i+1))) (s : Orbit (cell m B R.L i)),
      JointB (apt m B R.L i) (seine (apt m B R.L i) F q J.d Z (S i s),S i s) J.roomX)

include hroof hsize hpose in
theorem meshStep_preserves (i : ℕ) (β : ℝ) (Q : Op Slot)
    (v : OrbitVector (cell m B R.L (i+1))) (hv : RG.Envelope v) :
    RG.Envelope (meshStep J q S X i β Q v) ∧
      orbitValue (meshStep J q S X i β Q v) = orbitValue v := by
  have hT : (V.L.op (k-1-i) (kint m B R.L i)).IsKernel β SU.group := by
    apply RG.StepData.isKernel
    rw [V.L.patch_x]
    exact V.L.cloth
  refine forestStep_preserves U (apt m B R.L i) (V.L.op (k-1-i) (kint m B R.L i))
    (S i) (S (i+1)) q J.d Q β (X.Q (i+1)).M v rfl (J.gran.trans (hsize i))
    (hpose i) J.hr.le W.health (hroof i).bill (hroof (i+1)).bill ⟨J.hv,J.knot⟩ ?_ hT hv
  obtain ⟨t,x,w,r,h,l,u⟩ := J.seed
  exact ⟨t,x,w,r,h,l.trans (hsize i),u⟩

include hroof hsize hpose in
theorem meshStep_descend (β : ℕ → ℝ) (Q : ℕ → Op Slot) {i : ℕ} (hi : i ≤ k)
    (v : OrbitVector (cell m B R.L k)) (hv : RG.Envelope v) :
    let step := fun i => meshStep J q S X i (β i) (Q i)
    RG.Envelope (descend (mesh m R.L) step i k v) ∧
      orbitValue (descend (mesh m R.L) step i k v) = orbitValue v :=
  descend_reading (mesh m R.L) (fun i => meshStep J q S X i (β i) (Q i)) hi
    (fun i _ => meshStep_preserves J q S X hroof hsize hpose i (β i) (Q i)) v hv

end
end Paper.Occupied
