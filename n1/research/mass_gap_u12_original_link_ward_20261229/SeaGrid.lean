import XuGap.SeaDiagonal
import XuGap.SeaProjection

/-!
# Kernel witnesses at all levels and the spectral resolution

The auxiliary inverse vanishes at the selected level and is never
applied to the selected singular space.
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder
open Finset XuGap.OriginalMeasure XuGap.ActualU1PolaritySpectralU01
namespace XuGap.Measured.Sea

variable {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix I I ℂ) (d : I → ℝ)

theorem space_level [Nonempty I] (h : star V * V = 1) (g : V * star V = 1) (x : ℝ) :
    ZeroProjection (level (spec V d) x) (space V d x) := by
  let t : I → ℝ := d - x • (1 : I → ℝ)
  have e : level (spec V d) x = spec V t := by
    rw [level,show t = d - x • 1 by rfl,spec_sub,spec_smul,spec_one _ g]
  have eb : block d x * block d x = block d x := by
    funext i
    simp only [Pi.mul_apply, block]
    split_ifs <;> simp
  have ez : block d x * t = 0 := by
    funext i
    by_cases hi : d i = x <;> simp [block, t, hi]
  have et : 1 - block d x = t * t⁻¹ := by
    funext i
    by_cases hi : d i = x
    · simp [block,t,hi]
    · simp [block,t,hi, sub_ne_zero.mpr hi]
  rw [e,space]
  refine ⟨?_,?_,?_,spec V t⁻¹,?_,?_⟩
  · rw [spec_mul _ h, eb]
  · rw [spec_mul _ h, ez]
    exact map_zero (specLinear V)
  · rw [spec_mul _ h,mul_comm t,ez]
    exact map_zero (specLinear V)
  · rw [spec_mul _ h,← et,spec_sub,spec_one _ g]
  · rw [spec_mul _ h,spec_mul _ h,mul_comm t]

structure Heights (A : Matrix I I ℂ) where
  points : Finset ℝ
  P : ℝ → Matrix I I ℂ
  range : ∀ x ∈ points, 0 ≤ x ∧ x ≤ 1
  total : ∑ x ∈ points, P x = 1
  fibre : ∀ x, ZeroProjection (level A x) (P x)
  adjoint : ∀ x, star (P x) = P x
  separate : ∀ {x y}, x ≠ y → P x * P y = 0
  outside : ∀ x ∉ points, P x = 0

theorem space_outside [Nonempty I] {x : ℝ} (hx : x ∉ grid d) : space V d x = 0 := by
  have e : block d x = 0 := by
    funext i
    have hn : d i ≠ x := fun h => hx (h ▸ grid_mem d i)
    simp [block, hn]
  rw [space,e]
  exact map_zero (specLinear V)

def diagonal_heights [Nonempty I] (h : star V * V = 1) (g : V * star V = 1)
    (p : (spec V d).PosSemidef) (q : (1-spec V d).PosSemidef) : Heights (spec V d) where
  points := grid d
  P := space V d
  range := diag_range V d h g p q
  total := space_sum V d g
  fibre := space_level V d h g
  adjoint := space_star V d
  separate := space_cross V d h
  outside _ := space_outside V d

def heightsOf [Nonempty I] (A : Matrix I I ℂ)
    (p : A.PosSemidef) (q : (1-A).PosSemidef) : Heights A := by
  let V := p.1.eigenvectorUnitary
  let d := p.1.eigenvalues
  have e : A = spec V.val d := p.1.spectral_theorem
  exact e.symm ▸ diagonal_heights V.val d V.property.1 V.property.2
    (by rw [← e]; exact p) (by rw [← e]; exact q)

#print axioms XuGap.Measured.Sea.space_level
#print axioms XuGap.Measured.Sea.Heights
#print axioms XuGap.Measured.Sea.space_outside
#print axioms XuGap.Measured.Sea.diagonal_heights
#print axioms XuGap.Measured.Sea.heightsOf

end XuGap.Measured.Sea
