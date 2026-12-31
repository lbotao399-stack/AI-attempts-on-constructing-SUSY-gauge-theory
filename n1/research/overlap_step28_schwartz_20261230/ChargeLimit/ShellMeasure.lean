import ChargeLimit.ShellBudget
import ChargeLimit.EquationLimit

/-! Write the exact raw auxiliary test on the joint grid. The removed
power of the spacing is the derivative normalization. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

open Cubes (sample degree Controls)
open Finite (MatrixZ)
open Center (product read ext)
variable {Z : MatrixZ} {l : Fin k → Paper.Field} {β : ℝ} {κ : SU2 → ℝ}
  {K : Set (Points (k+1))} {e : Option Bool} {w : Fin (k+1) → Lattice N}

open LatticeWard (Current pair place sum_place probe)

lemma restored (r : Fin (k+1)) (x : Lattice N) (y : Fin k → Lattice N) :
    rest r (place r x y) = y :=
  funext fun i => LatticeWard.place_skip r x y i

lemma volume (ha : 0 < a) (β : ℝ) (k : ℕ) :
    ward β a * (a:ℂ)^(4*(k+1)) = (4/β:ℂ) * (a:ℂ)^(4*k+3) := by
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [ward,show 4*(k+1) = (4*k+3)+1 by omega,pow_succ]
  field_simp

def raw (u v : ℂ) (β : ℝ) (hc : IsCutoff κ) (Z : MatrixZ) (J : Current N)
    (l : Fin k → Paper.Field) (α : Fin 4) (r : Fin (k+1)) (w : Fin (k+1) → Lattice N) :=
  pair β κ (Finite.letters Z l (rest r w)) (Equation.breaking u v β hc J (w r) α)

theorem grid (ha : 0 < a) (u v : ℂ) (β : ℝ) (hc : IsCutoff κ) (Z : MatrixZ) (J : Current N)
    (l : Fin k → Paper.Field) (α : Fin 4) (r : Fin (k+1)) (g : Points (k+1) → ℂ) :
    Equation.reading u v β hc a Z J α r l g =
      ward β a * Cubes.sum a (fun w => g (sample a w) * raw u v β hc Z J l α r w) := by
  rw [Cubes.sum,← Finset.mul_sum,← mul_assoc,volume ha,sum_place r,Equation.reading]
  simp only [raw,restored,LatticeWard.place_self]
  rfl

end ChargeLimit.Separated
