import Su2Block.Tree

/-! Internal legs of the prescribed tree cannot cross any spin cut. The hypotheses specify their actual fine coordinates. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open SeaRoots

theorem coord_ext {x y : Site n} (h : ∀ μ, coord x μ = coord y μ) : x = y :=
  Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))

theorem coord_step [NeZero n] (x : Site n) (μ ν : Fin 4) :
    coord (advance x μ) ν = if μ = ν then coord x ν + 1 else coord x ν := by
  fin_cases ν <;> rfl

def segment (μ : Fin 4) (v : Fin 3 → Site 3) : Prop :=
  (∀ i, coord (v i) μ = i) ∧ ∀ i j ν, μ ≠ ν → coord (v i) ν = coord (v j) ν

theorem leg_step [NeZero n] (x : Site n) {μ : Fin 4} {v : Fin 3 → Site 3} (hv : segment μ v)
    (i j : Fin 3) (hi : i.val+1 = j.val) :
    advance (cells n (x,v i)) μ = cells n (x,v j) ∧
    spinSeam (cells n (x,v i)) μ = 1 := by
  constructor
  · apply coord_ext
    intro ν
    rw [coord_step,cell_coord,cell_coord]
    by_cases h : μ = ν
    · subst ν
      rw [if_pos rfl,hv.1,hv.1,fin_internal _ i j hi]
    rw [if_neg h,hv.2 i j ν h]
  rw [spinSeam,cell_coord,hv.1,finProdFinEquiv_apply_val,if_neg]
  dsimp
  omega

theorem leg_gauge [NeZero n] (g : Frames (n*3)) (U : Config (n*3)) (x : Site n)
    (μ : Fin 4) (v : Fin 3 → Site 3) (hv : segment μ v) (i : Fin 3) :
    leg (SeaRoots.gauge g U) x μ v i =
      g (cells n (x,v 0)) * leg U x μ v i * (g (cells n (x,v i)))⁻¹ := by
  have h₁ := (leg_step x hv 0 1 rfl).1
  have h₂ := (leg_step x hv 1 2 rfl).1
  fin_cases i <;> simp [leg,SeaRoots.gauge,h₁,h₂,mul_assoc]

end XuGap.Su2Construction.Block
end
