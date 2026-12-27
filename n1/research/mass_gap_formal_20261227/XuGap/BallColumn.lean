import XuGap.BallFamily

/-!
# The untruncated odd column and its spatial box bound
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q A B : Module.End ℂ D} {G : Superalgebra D}
    {P : ℝ → H →L[ℂ] H} {e : ℝ} {z : ℂ} {r : EnergyCut (G.P 0) P} {he : 0 < e}
    [CompleteSpace H] {R : ℝ} {f : ContDiffBump (0 : ℝ)}
    (a : BallFamily G Γ f R)

def BallFamily.column (r : EnergyCut (G.P 0) P) (he : 0 < e) (hu : e ≤ 1)
    (hz : ‖z‖ ≤ 1) (y : Spatial) : H →L[ℂ] H :=
  (D.subtype.comp ((gradedAction (G.realQ z) false (a.read y)).comp
    (r.core he.le))).mkContinuous (ballCost (timeBump f)) (fun x =>
      (a.orbit y).variation_cost a.full a.parity.power
        (G.real_control a.parity.power hz) _ _ (r.unit he.le hu x))

theorem BallFamily.column_cost (r : EnergyCut (G.P 0) P) (he : 0 < e) (hu : e ≤ 1)
    (hz : ‖z‖ ≤ 1) (y : Spatial) :
    ‖a.column r he hu hz y‖ ≤ ballCost (timeBump f) :=
  (a.column r he hu hz y).opNorm_le_bound (ballCost_nonneg _) (fun x =>
    (a.orbit y).variation_cost a.full a.parity.power
      (G.real_control a.parity.power hz) _ _ (r.unit he.le hu x))

def BallFamily.odd (r : EnergyCut (G.P 0) P) (he : 0 < e) (hu : e ≤ 1)
    (hz : ‖z‖ ≤ 1) : OddBand H R (ballCost (timeBump f)) (ballCost (timeBump f)) where
  A := a.column r he hu hz
  B := a.column r he hu hz
  contA x := variation_continuous a.orbit a.cont a.full (a.parity.core hz)
    (timeBump f) (r.core he.le x)
  contB x := variation_continuous a.orbit a.cont a.full (a.parity.core hz)
    (timeBump f) (r.core he.le x)
  boundA := a.column_cost r he hu hz
  boundB := a.column_cost r he hu hz
  locality _ _ hd x := a.anti hz hd (r.core he.le x)

def ballConstant (R : ℝ) (f : ContDiffBump (0 : ℝ)) :=
  oddConstant R (ballCost (timeBump f)) (ballCost (timeBump f)) spatialKernel

theorem BallFamily.box (r : EnergyCut (G.P 0) P) (he : 0 < e) (hu : e ≤ 1)
    (hz : ‖z‖ ≤ 1) {b : Fin 3 → ℝ} (hb : ∀ i, 0 < b i) (v : H) :
    ‖∫ y, boxKernel spatialKernel b 0 y • a.column r he hu hz y v‖ ≤
      ballConstant R f * √(b 0*b 1*b 2) * ‖v‖ :=
  (a.odd r he hu hz).box spatialKernel hb 0 v

omit [CompleteSpace H] in
theorem Superalgebra.cut_constant (G : Superalgebra D) (r : EnergyCut (G.P 0) P)
    (he : 0 < e) (z : ℂ) : bandAct (G.realCut r he.le z) false (P e) = 0 := by
  have h : G.realCut r he.le z * P e = P e * G.realCut r he.le z := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,G.real_cut_core,
      G.real_cut_core,G.real_preserve r he.le z _ (r.core_fixed he.le x)]
    have d : r.core he.le (P e x) = r.core he.le x := Subtype.ext (r.idem e he.le x)
    rw [d]
  change descentPhase • (G.realCut r he.le z * P e - P e * G.realCut r he.le z) = _
  rw [h,sub_self,smul_zero]

#print axioms XuGap.BallFamily.column_cost
#print axioms XuGap.BallFamily.box
#print axioms XuGap.Superalgebra.cut_constant

end XuGap
