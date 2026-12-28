import XuGap.ExactFibre

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# One orthogonal resolution, with a single atom per distinct value

The explicit diagonal model establishes existence and completeness.
The uniqueness result allows any other diagonalization.
-/

open XuGap.ActualU1PolaritySpectralU01
variable {I : Type} [Fintype I] [DecidableEq I] {V : Matrix I I ℂ}

def atLevel (d : I → ℝ) (t : ℝ) (i : I) : ℝ := if d i = t then 1 else 0

omit [DecidableEq I] in
theorem levels_unity (d : I → ℝ) :
    ∑ t ∈ univ.image d, atLevel d t = 1 := by
  funext i
  rw [sum_apply]
  simp [atLevel]

variable [Nonempty I]

theorem levels_resolve (h : V * star V = 1) (d : I → ℝ) :
    ∑ t ∈ univ.image d, spec V (atLevel d t) = 1 := by
  change ∑ t ∈ univ.image d, specLinear V (atLevel d t) = 1
  rw [← map_sum,levels_unity]
  exact spec_one V h

theorem level_fibre (a : star V * V = 1) (b : V * star V = 1) (d : I → ℝ) (t : ℝ) :
    IsFibre (spec V d) t (spec V (atLevel d t)) := by
  let u := d - t • (1 : I → ℝ)
  let e := atLevel d t
  let g : I → ℝ := fun i => (u i)⁻¹
  have zero : spec V (0 : I → ℝ) = 0 := map_zero (specLinear V)
  have shift : spec V d - (t:ℂ) • 1 = spec V u := by
    rw [spec_sub,spec_smul,spec_one V b]
  have sq : e * e = e := by
    funext i
    simp only [Pi.mul_apply,e,atLevel]
    split <;> simp
  have annihilates : e * u = 0 := by
    funext i
    by_cases z : d i = t <;> simp [e,u,atLevel,z]
  have rest : 1-e = u*g := by
    funext i
    by_cases z : d i = t
    · simp [g,e,u,atLevel,z]
    · simp [g,e,u,atLevel,z,mul_inv_cancel₀ (sub_ne_zero.mpr z)]
  unfold IsFibre
  rw [shift]
  refine ⟨?_,?_,?_,spec V g,?_,?_⟩
  · rw [spec_mul V a,sq]
  · rw [spec_mul V a,annihilates,zero]
  · rw [spec_mul V a,mul_comm u,annihilates,zero]
  · rw [spec_mul V a,← rest,spec_sub,spec_one V b]
  · rw [spec_mul V a,spec_mul V a,mul_comm u]

#print axioms XuGap.OriginalMeasure.Occupied.levels_unity
#print axioms XuGap.OriginalMeasure.Occupied.levels_resolve
#print axioms XuGap.OriginalMeasure.Occupied.level_fibre

end XuGap.OriginalMeasure.Occupied
