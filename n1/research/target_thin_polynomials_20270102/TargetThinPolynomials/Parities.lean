import TargetThinPolynomials.Schwartz

/-! The two parity masks partition the same absolute sum before the triangle inequality. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {N : ℕ+} {d : ℝ}
def tile (d : ℝ) (f : Test) (x : Lattice N) (b : Bool) (u : Point4) : ℂ :=
  ((d / N : ℝ) : ℂ)^4 *
    (if decide (Even (∑ i, u i)) = b then f (grid d (x,u)) else 0)

theorem tile_norm (hd : 0 < d) (f : Test) (x : Lattice N) (b : Bool) (u : Point4) :
    ‖tile d f x b u‖ =
      if decide (Even (∑ i, u i)) = b then cell d f (x,u) else 0 := by
  rw [tile, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < d/N by positivity)]
  split <;> simp [cell]

theorem cell_summable (hd : 0 < d) (f : Test) :
    Summable (cell (N := N) d f) :=
  summable_of_sum_le (fun j => cell_nonneg d f j) (sum_cell hd f)

theorem tile_summable (hd : 0 < d) (f : Test) (x : Lattice N) (b : Bool) :
    Summable fun u => ‖tile d f x b u‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    ?_ ((cell_summable hd f).prod_factor x)
  intro u
  rw [tile_norm hd]
  split
  · exact le_rfl
  · exact cell_nonneg _ _ _

theorem tile_pair (hd : 0 < d) (f : Test) (x : Lattice N) :
    (∑ b : Bool, ‖((d / N : ℝ) : ℂ)^4 * wrapped d b f (position (d/N) x)‖) ≤
      ∑' u, cell d f (x,u) := by
  have h (b : Bool) : ‖((d / N : ℝ) : ℂ)^4 * wrapped d b f (position (d/N) x)‖ ≤
      ∑' u, ‖tile d f x b u‖ := by
    rw [wrapped, ← tsum_mul_left]
    exact norm_tsum_le_tsum_norm (tile_summable hd f x b)
  rw [Fintype.sum_bool]
  refine (add_le_add (h true) (h false)).trans ?_
  rw [← (tile_summable hd f x true).tsum_add (tile_summable hd f x false)]
  exact le_of_eq (tsum_congr fun u => by
    rw [tile_norm hd, tile_norm hd]
    cases decide (Even (∑ i, u i)) <;> simp)

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.tile
#print axioms TargetThinPolynomials.tile_norm
#print axioms TargetThinPolynomials.cell_summable
#print axioms TargetThinPolynomials.tile_summable
#print axioms TargetThinPolynomials.tile_pair
