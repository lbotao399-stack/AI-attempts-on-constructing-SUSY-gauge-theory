import SectorGap.MicroAxis
import LatticeDag.Split.Ring.Expansion

/-!
# What the sharp expansion gives at dimensions three and three

Use the coefficient estimate before regularization, with output
weight twelve and the last empty filtration step five. The energy
bound need only be applied on the diagonal of the smooth domain.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace SectorGap.Micro

variable {T : Theory} {D : Decomposition T}

open Turn LatticeGap.Xi LatticeDag.RingSplit

theorem sharp (five : T.dim 5 = ⊥) {mom : Word T.L → ℂ}
    (expand : SharpRemainder T mom 6 6 12)
    {c : E4 → E4 → T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ}
    (number : ∀ V W x y, x ≠ y → IsNumber T mom V W x y (c x y V W))
    {V W : T.L} (hv : V ∈ T.dim 6) (hw : W ∈ T.dim 6) : Sharp T V W := by
  obtain ⟨δ,k,hδ,core⟩ := expand
  obtain ⟨R,Z,hr,_,data⟩ := core 1
  obtain ⟨_,_,size,_,C,energy⟩ := data V hv W hw
  refine ⟨R,δ,|C|,k,fun d => c 0 (space d) V W,fun d => Z 0 (space d) V W,
    hr,hδ,abs_nonneg _,?_,?_⟩
  · intro ℓ
    obtain ⟨B,e⟩ := size 5 ℓ fun U hU => by
      rw [five,Submodule.mem_bot] at hU
      rw [hU,map_zero]
    refine ⟨B,fun d hd le => ?_⟩
    have t := e 0 (space d) (shape hd le)
    rw [dist_space hd,show (((5 : ℕ) : ℝ) - 1 - ((12 : ℕ) : ℝ)) / 2 = -4 by norm_num] at t
    exact t
  · intro d hd le A b hA hb v
    have inShape := shape hd le
    have t := energy 0 (space d) inShape rfl (zero_time d) A b _
      hA hb (number V W _ _ inShape.1) v v
    rw [dist_space hd,mul_assoc (C * d^δ)] at t
    exact t.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hd.le δ))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

end SectorGap.Micro

#print axioms SectorGap.Micro.sharp
