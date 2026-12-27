import XuGap.ConeStrict
import Mathlib.Analysis.InnerProductSpace.Projection

/-!
# A smooth energy core and commutator bounds for the resolvent argument
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D}

/-- The common core for N = 1+H. The spectral inverse preserves the core. -/
structure PowerCore (N : Module.End ℂ D) : Prop where
  dense : Dense (D : Set H)
  onto : Function.Surjective N
  symmetric : ∀ x y, ⟪N x,y⟫_ℂ = ⟪x,N y⟫_ℂ
  grows : ∀ x, ‖x‖ ≤ ‖N x‖

def CoreSkew (S : Module.End ℂ D) : Prop :=
  ∀ x y, ⟪S x,y⟫_ℂ = -⟪x,S y⟫_ℂ

/-- Integer loss one suffices, including for the zeroth derivative. -/
def EnergyRegular (N S : Module.End ℂ D) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D,
    ‖(((gradedAction N false)^j) S) x‖ ≤ C * ‖N x‖

theorem PowerCore.range (a : PowerCore N) (m : ℕ) :
    DenseRange fun x : D => ((N^m) x : H) := by
  have ho : Function.Surjective (N^m) := by
    induction m with
    | zero => exact fun y => ⟨y,rfl⟩
    | succ m h =>
      rw [pow_succ]
      exact h.comp a.onto
  show Dense (Set.range _)
  apply a.dense.mono
  intro x hx
  obtain ⟨y,hy⟩ := ho ⟨x,hx⟩
  exact ⟨y,congrArg Subtype.val hy⟩

theorem PowerCore.step (a : PowerCore N) (m : ℕ) (x : D) :
    ‖(N^m) x‖ ≤ ‖(N^(m+1)) x‖ := by
  rw [pow_succ']
  exact a.grows _

theorem PowerCore.grow (a : PowerCore N) (m : ℕ) (x : D) :
    ‖x‖ ≤ ‖(N^m) x‖ := by
  induction m with
  | zero => exact le_rfl
  | succ m h => exact h.trans (a.step m x)

theorem EnergyRegular.later (b : EnergyRegular N S) :
    EnergyRegular N (gradedAction N false S) := by
  intro j
  simpa only [pow_succ,Module.End.mul_apply] using b (j+1)

theorem EnergyRegular.control (a : PowerCore N) (b : EnergyRegular N S) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D, ‖(N^m) (S x)‖ ≤ C * ‖(N^(m+1)) x‖ := by
  induction m generalizing S with
  | zero => simpa only [pow_zero,Module.End.one_apply,zero_add,pow_one] using b 0
  | succ m ih =>
    obtain ⟨C,hc,h⟩ := ih b
    obtain ⟨K,hk,k⟩ := ih b.later
    refine ⟨C+K,add_nonneg hc hk,fun x => ?_⟩
    have e : (N^(m+1)) (S x) =
        (N^m) (S (N x)) + (N^m) (gradedAction N false S x) := by
      rw [pow_succ,gradedAction_even,LinearMap.sub_apply,Module.End.mul_apply,
        Module.End.mul_apply,Module.End.mul_apply,map_sub,add_sub_cancel]
    rw [e,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [pow_succ N (m+1)]
      exact h (N x)
    exact (k x).trans (mul_le_mul_of_nonneg_left (a.step (m+1) x) hk)

#print axioms XuGap.PowerCore.range
#print axioms XuGap.PowerCore.step
#print axioms XuGap.PowerCore.grow
#print axioms XuGap.EnergyRegular.later
#print axioms XuGap.EnergyRegular.control

end XuGap
