import XuGap.HookProjectPair
import XuGap.StressEntry
import XuGap.StressSum

/-!
# The weak hook identity for the actual compact multiplet tests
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
variable (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))
    (t : HookIdx → HookIdx → HookIdx → HookFn)
    (hc : ∀ a b d, HasCompactSupport (t a b d).val)

include matchTest hc in
theorem MultipletChart.hook_tests (h : IsHook t) :
    (∑ a, ∑ b, ∑ d, tensorWeight a b d • Z.fields.tensors i (a,b,d) (t a b d)) =
      ∑ a, ∑ b, ∑ d, tensorWeight a b d •
        C.onHooks (cartesian (F.rawTensor U κ l) a b d) (t a b d) := by
  refine Eq.trans ?_ (hookContract_signed C.onHooks (F.rawTensor U κ l) h)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => ?_
  rw [ContinuumFields.tensors,C.match_onHooks (matchTest (a,b,d)) (hc a b d)]
  rfl

include matchTest hc in
theorem MultipletChart.stress_identity (hl : l = Complex.I ∨ l = -Complex.I) (h : IsHook t) :
    (∑ a, ∑ b, ∑ d, tensorWeight a b d • Z.fields.tensors i (a,b,d) (t a b d)) =
      (∑ b, ∑ d, C.stressTwo U b d (∑ a, hookSign a • hookD a (t a b d))) +
      realStarCoeff κ • (∑ a, ∑ b,
        dualDivergence C.currentThree a b (∑ d, hookSign d • hookD d (t a b d))) := by
  rw [C.hook_tests U i matchTest t hc h]
  refine Eq.trans ?_ (stress_pair_order (C.stressTwo U) (dualDivergence C.currentThree)
    (realStarCoeff κ) t)
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => C.stress_entry U κ hl a b d (hc a b d)

#print axioms XuGap.MultipletChart.hook_tests
#print axioms XuGap.MultipletChart.stress_identity

end XuGap
