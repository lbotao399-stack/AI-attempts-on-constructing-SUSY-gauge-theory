import TargetShortDistance.Odd
import TargetShortDistance.Spin

/-! Pull the fixed magnetic spin row through an arbitrary normalizing matrix on literal strength labels. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

abbrev Strength := Fin 4 × Fin 4 × Fin 4
abbrev Rotation := ℕ → Matrix Strength Strength ℂ

def magneticRow (Z : Rotation) : Components := fun n _ μ ν α =>
  ∑ i, magneticSpinRow i * Z n (0,1,i) (μ,ν,α)

theorem magnetic_entries (Z : Rotation) (n : ℕ) (k : Fin 4) (μ ν α : Fin 4) :
    odd (magneticRow Z) n k (.strength μ ν α) =
    Z n (0,1,0) (μ,ν,α) + Z n (0,1,3) (μ,ν,α) := by
  rw [odd,magneticRow,Fin.sum_univ_four]
  change 1 * _ + 0 * _ + 0 * _ + 1 * _ = _
  simp only [zero_mul,one_mul,add_zero]

theorem magnetic_bilinear (Z : Rotation) (n : ℕ) (k : Fin 4) (b : Bool) :
    odd (magneticRow Z) n k (.bilinear b) = 0 := rfl

end
end TargetReconstruction.ShortTest
