import D4Bridge.PairRows

/-! The action on arbitrary tensors is determined by its action on paired powers. Row separation avoids a prior representation or choice of basis in the field space. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {m n : ℕ}
theorem pair_dual_pull (M : Module.End ℂ WeylPair) (q : Module.Dual ℂ (BiSpin m n)) :
    ∃ p : Module.Dual ℂ (BiSpin m n), ∀ u d, p (spinPairPower m n u d) =
      q (spinPairPower m n (M u) (dottedMap M d)) := by
  have hq : q ∈ Submodule.span ℂ (range (pairFunctional m n)) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro x hx
    have hz : x = 0 := pair_detect fun z => ((Submodule.mem_iInf _).mp hx) z
    simp [hz]
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨z,rfl⟩ := hq
    exact pair_row_pull m n M z
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p+q,fun u d => by simp only [LinearMap.add_apply,hp,hq]⟩
  | smul a _ _ hp =>
    obtain ⟨p,hp⟩ := hp
    exact ⟨a • p,fun u d => by simp only [LinearMap.smul_apply,hp]⟩

def pairTransform (m n : ℕ) (M : Module.End ℂ WeylPair) : Module.End ℂ (BiSpin m n) :=
  LinearMap.pi fun i => (pair_dual_pull M
    (LinearMap.proj i : Module.Dual ℂ (BiSpin m n))).choose

theorem pair_transform (m n : ℕ) (M : Module.End ℂ WeylPair) (u d : WeylPair) :
    pairTransform m n M (spinPairPower m n u d) = spinPairPower m n (M u) (dottedMap M d) := by
  ext i
  exact (pair_dual_pull M (LinearMap.proj i : Module.Dual ℂ (BiSpin m n))).choose_spec u d

theorem pair_transform_mul (m n : ℕ) (M N : Module.End ℂ WeylPair) :
    pairTransform m n (M*N) = pairTransform m n M * pairTransform m n N := by
  apply spinPair_ext
  intro u d
  simp [pair_transform,Module.End.mul_apply,dottedMap]

theorem pair_transform_one (m n : ℕ) : pairTransform m n 1 = 1 := by
  apply spinPair_ext
  intro u d
  simp [pair_transform,dottedMap]

#print axioms XuGap.NativeSchwartz.pair_dual_pull
#print axioms XuGap.NativeSchwartz.pairTransform
#print axioms XuGap.NativeSchwartz.pair_transform
#print axioms XuGap.NativeSchwartz.pair_transform_mul
#print axioms XuGap.NativeSchwartz.pair_transform_one
end XuGap.NativeSchwartz
