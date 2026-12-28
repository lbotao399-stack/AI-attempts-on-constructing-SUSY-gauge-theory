import XuGap.PhysicalLower
import XuGap.DualDerivative
import XuGap.DensityDerivative

/-!
# The dual curl is the distributional divergence of the axial current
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

theorem PointMultiplet.raised_curl (F : PointMultiplet Z.fields.susy V τ)
    (i j : HookIdx) :
    ((hookSign i * hookSign j:ℝ):ℂ) • F.lowerStar i j =
      ∑ k, F.axisEnd k (axialThree F.lowerJ i j k) := by
  rw [axialThree_divergence,lowerStar,raisedDual_star]
  apply congrArg (fun u => raisedDual u i j)
  funext a b
  rw [readTwo_exterior,F.ordered_lower,F.ordered_lower]

def MultipletChart.currentThree (i j k : HookIdx) :=
  C.onHooks (axialThree F.lowerJ i j k)

theorem MultipletChart.onHooks_real (r : ℝ) (v : V) (g : HookFn) :
    C.onHooks ((r:ℂ) • v) g = r • C.onHooks v g := by
  rw [map_smul,LinearMap.smul_apply]
  exact Complex.coe_smul r _

theorem MultipletChart.onHooks_curl (i j : HookIdx) (hf : HasCompactSupport f.val) :
    (hookSign i * hookSign j) • C.onHooks (F.lowerStar i j) f =
      dualDivergence C.currentThree i j f := by
  rw [← C.onHooks_real,F.raised_curl,map_sum,
    LinearMap.sum_apply,dualDivergence,LinearMap.neg_apply,LinearMap.sum_apply]
  simp only [currentThree,C.test_derivative _ _ hf,LinearMap.comp_apply,Finset.sum_neg_distrib]

theorem MultipletChart.current_exchange (i j k : HookIdx) :
    C.currentThree i j k = -C.currentThree k j i := by
  rw [currentThree,currentThree,axialThree_exchange F.lowerJ i j k,map_neg]

theorem MultipletChart.current_last (i j k : HookIdx) :
    C.currentThree i j k = -C.currentThree i k j := by
  rw [currentThree,currentThree,axialThree_last F.lowerJ i j k,map_neg]

#print axioms XuGap.PointMultiplet.raised_curl
#print axioms XuGap.MultipletChart.onHooks_real
#print axioms XuGap.MultipletChart.onHooks_curl
#print axioms XuGap.MultipletChart.current_exchange
#print axioms XuGap.MultipletChart.current_last

end XuGap
