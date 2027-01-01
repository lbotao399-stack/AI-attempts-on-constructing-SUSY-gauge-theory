import ReadingFit.Stencil
import XuGap.ActualU1AdjointAlgebraU01

/-! A path product in SU(2) transports each colour to the common root. The adjoint_dot has no complex conjugation. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

open Matrix XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01

abbrev Triplet := Fin 3 → ℂ
abbrev Sections (d : ℕ) := Grid d → Spin → Triplet
abbrev Frames (d : ℕ) := Grid d → SU2

theorem adjoint_dot (u : SU2) (v w : Triplet) :
    (adMatrix u *ᵥ v) ⬝ᵥ (adMatrix u *ᵥ w) = v ⬝ᵥ w := by
  have e : (adMatrix u)ᵀ = star (adMatrix u) := by
    ext i j
    change (adjColor u j i:ℂ) = star (adjColor u j i:ℂ)
    rw [Complex.star_def,Complex.conj_ofReal]
  rw [← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,e,adjoint_unitaryL,one_mulVec]

theorem pull_sites {ι : Type} [Fintype ι] (u : SU2) (x : ι → Triplet) :
    adMatrix u *ᵥ (∑ i, x i) = ∑ i, adMatrix u *ᵥ x i :=
  map_sum (toLin' (adMatrix u)) x Finset.univ

variable {d : ℕ}
def draw (f : Weights d) (U : Frames d) (x : Sections d) : Triplet :=
  ∑ y, ∑ j, f y j • (adMatrix (U y) *ᵥ x y j)

def moved (u : SU2) (V U : Frames d) : Frames d := fun y => u * U y * (V y)⁻¹
def turned (V : Frames d) (x : Sections d) : Sections d := fun y j => adMatrix (V y) *ᵥ x y j

theorem draw_root (f : Weights d) (u : SU2) (V U : Frames d) (x : Sections d) :
    draw f (moved u V U) (turned V x) = adMatrix u *ᵥ draw f U x := by
  simp only [draw,moved,turned,pull_sites,mulVec_smul,mulVec_mulVec,← adjoint_mul,
    inv_mul_cancel_right]

end ReadingFit

#print axioms ReadingFit.adjoint_dot
#print axioms ReadingFit.pull_sites
#print axioms ReadingFit.draw_root
