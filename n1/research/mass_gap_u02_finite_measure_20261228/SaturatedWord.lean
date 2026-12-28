import XuGap.RadicalRestriction
import XuGap.FrameDeterminant

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Exact saturated polynomial, including singular gauge configurations
-/

variable {N k : ℕ}

def Detects (A : Kernel N) (f : Rows N k) :=
  ∀ z : Row N, z ᵥ* A = 0 → (∀ j, z ⬝ᵥ f j = 0) → z = 0

def pairing (A : Kernel N) (f g : Rows N k) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => duals A f i ⬝ᵥ g j

variable [NeZero N] (A : Kernel N) (s : Skew A)
  (f g : Rows N k) (h : Below A k) (e : Even k) (hf : orderedWord N k A f ≠ 0)
include s h e hf

theorem saturated_det :
    orderedWord N k A g = orderedWord N k A f * (pairing A f g).det := by
  rw [← frame_det]
  apply same_restriction A s h e
  intro z hz j
  rw [kernel_expand A f s hf z hz (g j),dotProduct_comm z,combine_dot]
  apply sum_congr rfl
  intro i _
  rw [pairing,dotProduct_comm z (f i),mul_comm]
  rfl

theorem pairing_unit (hg : Detects A g) : IsUnit (pairing A f g) := by
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro u v he
  dsimp only at he
  let d := u - v
  have td : d ᵥ* pairing A f g = 0 := by
    unfold d
    rw [Matrix.sub_vecMul,he,sub_self]
  let D := Matrix.of (duals A f)
  have z : d ᵥ* D = 0 := by
    apply hg _ (combine_kernel A _ (dual_kernel A f s h e) d)
    intro j
    rw [combine_dot]
    exact congrFun td j
  apply sub_eq_zero.mp
  funext j
  have y : (d ᵥ* D) ⬝ᵥ f j = d j := leading_pairing A f hf d j
  rw [z,zero_dotProduct] at y
  exact y.symm

omit h e hf in
theorem saturation_iff (ev : Even N) (hk : nullity A = k) :
    orderedWord N k A g ≠ 0 ↔ Detects A g := by
  obtain ⟨b,t,p,_⟩ := leading_degree A s ev
  rw [hk] at b t p
  refine ⟨kernel_detected A s g,fun hg => ?_⟩
  obtain ⟨f,hn⟩ := t
  rw [saturated_det A s f g b p hn]
  exact mul_ne_zero hn (isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (pairing_unit A s f g b p hn hg)))

omit h e hf in
theorem unsaturated_zero (ev : Even N) (hk : k < nullity A) :
    orderedWord N k A g = 0 :=
  (leading_degree A s ev).1 k hk g

#print axioms XuGap.OriginalMeasure.saturated_det
#print axioms XuGap.OriginalMeasure.pairing_unit
#print axioms XuGap.OriginalMeasure.saturation_iff
#print axioms XuGap.OriginalMeasure.unsaturated_zero

end XuGap.OriginalMeasure
