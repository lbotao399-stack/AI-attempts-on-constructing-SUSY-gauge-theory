import ForestMesh
import OrbitScalar

/-! # Gauge pullback of a scalar insertion on the actual meshed forest

The microscopic endpoint k fixes the reverse operator index throughout
the recursion. Only the scalar test is pulled to the fine lattice.
The vectors descend with the given looms, normalization and gluino.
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
section Pull
variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    (V : Grace K R L) (m B : Side) (β : ℕ → ℝ) {i k : ℕ}

theorem meshKernel (k i : ℕ) (b : ℝ) :
    (V.L.op (k-1-i) (kint m B R.L i)).IsKernel b SU.group := by
  apply RG.StepData.isKernel
  rw [V.L.patch_x]
  exact V.L.cloth

/-- Pull an observing-scale scalar test to the microscopic endpoint. -/
def meshPull (hi : i ≤ k) (g : Orbit (cell m B R.L i) → ℂ) :
    Orbit (cell m B R.L k) → ℂ :=
  Nat.leRecOn (C := fun j => Orbit (cell m B R.L j) → ℂ) hi
    (fun {j} => scalarPull (V.L.op (k-1-j) (kint m B R.L j)) (β j)) g

theorem meshPull_self (g : Orbit (cell m B R.L i) → ℂ) :
    meshPull V m B β (le_refl i) g = g := by
  rw [meshPull,Nat.leRecOn_self]

theorem meshPull_step (hi : i < k) (g : Orbit (cell m B R.L i) → ℂ) :
    meshPull V m B β hi.le g = meshPull V m B β (show i+1 ≤ k from hi)
      (scalarPull (V.L.op (k-1-i) (kint m B R.L i)) (β i) g) := by
  unfold meshPull
  exact (Nat.leRecOn_succ_left (C := fun j => Orbit (cell m B R.L j) → ℂ)
    (next := fun {j} => scalarPull (V.L.op (k-1-j) (kint m B R.L j)) (β j)) g hi.le hi).symm

theorem meshPull_measurable (hi : i ≤ k) (g : Orbit (cell m B R.L i) → ℂ) (hg : Measurable g) :
    Measurable (meshPull V m B β hi g) := by
  induction hi using Nat.decreasingInduction with
  | self => rwa [meshPull_self]
  | of_succ i hi ih =>
    rw [meshPull_step V m B β hi]
    exact ih _ (scalarPull_measurable _ _ g (meshKernel V m B k i (β i)) hg)

theorem meshPull_le (hi : i ≤ k) (g : Orbit (cell m B R.L i) → ℂ)
    {b : ℝ} (hb : ∀ s, ‖g s‖ ≤ b) :
    ∀ u, ‖meshPull V m B β hi g u‖ ≤ b := by
  induction hi using Nat.decreasingInduction with
  | self => rwa [meshPull_self]
  | of_succ i hi ih =>
    rw [meshPull_step V m B β hi]
    exact ih _ (scalarPull_le _ _ g (meshKernel V m B k i (β i)) hb)

/-- At strictly positive pull depth the output depends only on the gauge field. -/
theorem meshPull_gauge (hi : i < k) (g : Orbit (cell m B R.L i) → ℂ)
    {u v : Orbit (cell m B R.L k)} (h : u.1 = v.1) :
    meshPull V m B β hi.le g u = meshPull V m B β hi.le g v := by
  cases k with
  | zero => omega
  | succ k =>
    unfold meshPull
    rw [Nat.leRecOn_succ (Nat.le_of_lt_succ hi)]
    unfold scalarPull
    rw [h]

end Pull

variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {m N B : Side} {U : Grasp V.U B δ} {W : GivenX V U}
    (J : Robes N V W) (q : Chi) (S : ∀ i, Loom (cell m B R.L i))
    {k : ℕ} (X : V.L.Last U W.C m k)

variable (hroof : ∀ i, Roof _ J.k J.roomX J.n (S i))
    (hsize : ∀ i, J.h ≤ (cell m B R.L i).val)
    (hpose : ∀ i, ∀ (F : Forest (ratio (apt m B R.L i)))
      (Z : Pane (cell m B R.L (i+1))) (s : Orbit (cell m B R.L i)),
      JointB (apt m B R.L i) (seine (apt m B R.L i) F q J.d Z (S i s),S i s) J.roomX)


include hroof hsize hpose

theorem meshStep_scalar_retained (i : ℕ) (β : ℝ) (Q : Op Slot)
    (v : OrbitVector (cell m B R.L (i+1))) (hv : RG.Envelope v)
    (g : Orbit (cell m B R.L i) → ℂ) (hg : Measurable g) {b : ℝ} (hb : ∀ s, ‖g s‖ ≤ b) :
    retainedRatio (meshStep J q S X i β Q v)
        (fun s => g s • (1 : FC (Single (cell m B R.L i)))) =
      retainedRatio v (fun u =>
        scalarPull (V.L.op (k-1-i) (kint m B R.L i)) β g u •
          (1 : FC (Single (cell m B R.L (i+1))))) := by
  have hT := meshKernel V m B k i β
  refine forest_scalar_retained U (apt m B R.L i) (V.L.op (k-1-i) (kint m B R.L i))
    (S i) (S (i+1)) q J.d Q β (X.Q (i+1)).M v rfl (J.gran.trans (hsize i))
    (hpose i) J.hr.le W.health hT g hg hb ?_
  refine forestTransfer_integrable U (apt m B R.L i) (V.L.op (k-1-i) (kint m B R.L i))
    (S i) (S (i+1)) q J.d Q β (X.Q (i+1)).M v rfl (J.gran.trans (hsize i))
    (hpose i) J.hr.le W.health (hroof i).bill (hroof (i+1)).bill ⟨J.hv,J.knot⟩ ?_ hv hT
  obtain ⟨t,x,w,r,h,l,u⟩ := J.seed
  exact ⟨t,x,w,r,h,l.trans (hsize i),u⟩

theorem meshPull_retained (β : ℕ → ℝ) (Q : ℕ → Op Slot) {i : ℕ} (hi : i ≤ k)
    (v : OrbitVector (cell m B R.L k)) (hv : RG.Envelope v)
    (g : Orbit (cell m B R.L i) → ℂ) (hg : Measurable g) {b : ℝ} (hb : ∀ s, ‖g s‖ ≤ b) :
    let step := fun j => meshStep J q S X j (β j) (Q j)
    retainedRatio v (fun u => meshPull V m B β hi g u • (1 : FC (Single (cell m B R.L k)))) =
      retainedRatio (descend (mesh m R.L) step i k v)
        (fun s => g s • (1 : FC (Single (cell m B R.L i)))) := by
  dsimp only
  induction hi using Nat.decreasingInduction with
  | self => rw [meshPull_self,descend_self]
  | of_succ i hi ih =>
    have hw := (meshStep_descend J q S X hroof hsize hpose β Q hi v hv).1
    rw [meshPull_step V m B β hi,descend_recurrence _ _ hi,
      meshStep_scalar_retained J q S X hroof hsize hpose i (β i) (Q i) _ hw g hg hb]
    exact ih _ (scalarPull_measurable _ _ g (meshKernel V m B k i (β i)) hg)
      (scalarPull_le _ _ g (meshKernel V m B k i (β i)) hb)

end
end Paper.Occupied
