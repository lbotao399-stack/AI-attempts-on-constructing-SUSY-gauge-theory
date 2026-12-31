import PairedWords.InsideSite
import PairedWords.Stencil
import PairedWords.StrictLeft

/-! All integer displacements of a fixed dimension shrink, uniformly in the site's position in the box. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {tr : Trajectory} {i N d : ℕ} {p q : Mark} {l : Word} {δ : ℝ}
variable {D : Notes tr}

theorem vector_limit (tr : Trajectory) (u : Fin 4 → ℤ) :
    Tendsto (fun N => latticeVec tr N u) atTop (𝓝 0) := by
  let w : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun ν => (u (ν-1) : ℝ)
  have e (N : ℕ) : latticeVec tr N u = tr.a N • w := by
    ext ν
    rw [vec_apply]
    rfl
  simpa only [e,zero_smul] using tr.a_lim.smul_const w

def Small (tr : Trajectory) (N d : ℕ) (δ : ℝ) : Prop :=
  ∀ u : Fin 4 → ℤ, (∀ ν, |u ν| ≤ d) → ‖latticeVec tr N u‖ ≤ δ/8

theorem eventually_small (tr : Trajectory) (d : ℕ) (hd : 0 < δ) :
    ∀ᶠ N in atTop, Small tr N d δ := by
  let B : Set (Fin 4 → ℤ) := Set.Icc (fun _ => -(d:ℤ)) (fun _ => (d:ℤ))
  have hb : B.Finite := Set.finite_Icc _ _
  have he : ∀ᶠ N in atTop, ∀ u ∈ B, ‖latticeVec tr N u‖ ≤ δ/8 := by
    rw [eventually_all_finite hb]
    intro u _
    exact ((vector_limit tr u).norm.eventually (ge_mem_nhds (by simp; positivity)))
  exact he.mono fun N hN u hu => hN u ⟨fun j => (abs_le.mp (hu j)).1,fun j => (abs_le.mp (hu j)).2⟩

#print axioms PairedWords.vector_limit
#print axioms PairedWords.Small
#print axioms PairedWords.eventually_small

end PairedWords
end
