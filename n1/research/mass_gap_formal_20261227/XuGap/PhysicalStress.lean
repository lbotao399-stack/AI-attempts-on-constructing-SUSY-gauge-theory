import XuGap.StressEntry
import XuGap.ThreeKernel

/-!
# Stress conservation and both locality statements on the common core
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}
variable (U : SpinStress V) {κ : ℝ} {l : ℂ}

def PointMultiplet.stressConserved (F : PointMultiplet Z.fields.susy V τ)
    (U : SpinStress V) : Prop :=
  ∀ j, ∑ k, F.axisEnd k (upperStress U j k) = 0

theorem MultipletChart.test_conservation (h : F.stressConserved U)
    (j : HookIdx) (hf : HasCompactSupport f.val) :
    ∑ k, C.stressTwo U j k (hookD k f) = 0 := by
  have e := congrArg (fun v => C.onHooks v f) (h j)
  simp only [map_sum,LinearMap.sum_apply,C.test_derivative _ _ hf,
    Finset.sum_neg_distrib,map_zero,LinearMap.zero_apply,neg_eq_zero] at e
  exact e


variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : PointLorentz C B} (P : PointParity R)
    (evenU : ∀ x y, SingleParity F false (U x y))

include P evenU in
theorem PointParity.stress_local (j k : HookIdx) :
    Z.fields.densityLocal (C.stressTwo U j k) := by
  apply P.test_local
  intro d
  have e (x y) : F.smear d true (U x y) = 0 := evenU x y d
  simp only [Bool.not_false,upperStress,readTwo,map_smul,pauliRead_map,e,
    pauliRead_zero,smul_zero]

include P in
theorem PointParity.three_local (i j k : HookIdx) :
    Z.fields.densityLocal (C.currentThree i j k) := by
  apply P.test_local
  intro d
  apply axialThree_kernel
  intro r
  have e (x : SpinSlot) : F.smear d true (F.J x.1 x.2) = 0 := F.current_parity x.1 x.2 d
  simp only [Bool.not_false,PointMultiplet.lowerJ,pauliRead_map,e,pauliRead_zero]

#print axioms XuGap.MultipletChart.test_conservation
#print axioms XuGap.PointParity.stress_local
#print axioms XuGap.PointParity.three_local

end XuGap
