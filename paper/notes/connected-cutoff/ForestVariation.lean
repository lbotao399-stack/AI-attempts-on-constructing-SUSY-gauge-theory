import ForestMesh
import OrbitVariation

/-! # Variation and almost everywhere congruence for the native mesh transfer

The bounds concern the integral of the norm of the scalar contraction.
No norm bound on the full Fock vector of the output is assumed.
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

variable (hroof : ∀ i, Roof _ J.k J.roomX J.n (S i))
    (hsize : ∀ i, J.h ≤ (cell m B R.L i).val)
    (hpose : ∀ i, ∀ (F : Forest (ratio (apt m B R.L i)))
      (Z : Pane (cell m B R.L (i+1))) (s : Orbit (cell m B R.L i)),
      JointB (apt m B R.L i) (seine (apt m B R.L i) F q J.d Z (S i s),S i s) J.roomX)


theorem meshStep_eq (i : ℕ) (β : ℝ) (Q : Op Slot)
    {u v : OrbitVector (cell m B R.L (i+1))} (h : u =ᵐ[city _] v) :
    meshStep J q S X i β Q u = meshStep J q S X i β Q v :=
  funext (forestIntegral_congr (apt m B R.L i) (V.L.op (k-1-i) (kint m B R.L i))
    (S i) (S (i+1)) q J.d Q β (X.Q (i+1)).M K.j h)

theorem meshStep_congr (i : ℕ) (β : ℝ) (Q : Op Slot)
    (u v : OrbitVector (cell m B R.L (i+1))) (h : u =ᵐ[city _] v) :
    meshStep J q S X i β Q u =ᵐ[city _] meshStep J q S X i β Q v :=
  Filter.EventuallyEq.of_eq (meshStep_eq J q S X i β Q h)

include hroof hsize hpose

theorem meshStep_contracts (i : ℕ) (β : ℝ) (Q : Op Slot)
    (v : OrbitVector (cell m B R.L (i+1))) (hv : RG.Envelope v) :
    RG.Envelope (meshStep J q S X i β Q v) ∧
      orbitNorm (meshStep J q S X i β Q v) ≤ orbitNorm v := by
  refine ⟨(meshStep_preserves J q S X hroof hsize hpose i β Q v hv).1, ?_⟩
  have hT : (V.L.op (k-1-i) (kint m B R.L i)).IsKernel β SU.group := by
    apply RG.StepData.isKernel
    rw [V.L.patch_x]
    exact V.L.cloth
  refine forest_norm_le U (apt m B R.L i) (V.L.op (k-1-i) (kint m B R.L i))
    (S i) (S (i+1)) q J.d Q β (X.Q (i+1)).M v rfl (J.gran.trans (hsize i))
    (hpose i) J.hr.le W.health hT ?_
  refine forestTransfer_integrable U (apt m B R.L i) (V.L.op (k-1-i) (kint m B R.L i))
    (S i) (S (i+1)) q J.d Q β (X.Q (i+1)).M v rfl (J.gran.trans (hsize i))
    (hpose i) J.hr.le W.health (hroof i).bill (hroof (i+1)).bill ⟨J.hv,J.knot⟩ ?_ hv hT
  obtain ⟨t,x,w,r,h,l,u⟩ := J.seed
  exact ⟨t,x,w,r,h,l.trans (hsize i),u⟩

theorem meshStep_descend_norm (β : ℕ → ℝ) (Q : ℕ → Op Slot) {i : ℕ} (hi : i ≤ k)
    (v : OrbitVector (cell m B R.L k)) (hv : RG.Envelope v) :
    let step := fun j => meshStep J q S X j (β j) (Q j)
    RG.Envelope (descend (mesh m R.L) step i k v) ∧
      orbitNorm (descend (mesh m R.L) step i k v) ≤ orbitNorm v :=
  descend_norm (mesh m R.L) (fun j => meshStep J q S X j (β j) (Q j)) k
    (fun j _ => meshStep_contracts J q S X hroof hsize hpose j (β j) (Q j)) hi v hv

end
end Paper.Occupied
