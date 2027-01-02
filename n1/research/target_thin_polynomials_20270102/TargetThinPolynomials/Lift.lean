import TargetThinPolynomials.BoxSum
import TargetThinGluino.Period

/-! Joint indexing of a residue and an arbitrary winding. This keeps the representative chosen by the original seam convention. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {N : ℕ+}

def liftedSite (j : Lattice N × Point4) : Point4 :=
  fun i => (j.1 i).valMinAbs + N.val * j.2 i

theorem liftedSite_injective : Function.Injective (liftedSite (N := N)) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  have e : x = y := by
    funext i
    have a := congrArg (fun k : ℤ => (k : ZMod N.val)) (congrFun h i)
    simpa [liftedSite] using a
  subst y
  have e' : u = v := by
    funext i
    have a : (N.val:ℤ) * u i = (N.val:ℤ) * v i := add_left_cancel (congrFun h i)
    exact mul_left_cancel₀ (by positivity : (N.val:ℤ) ≠ 0) a
  rw [e']

def grid (d : ℝ) (j : Lattice N × Point4) :=
  position (d/N) j.1 + d • winding j.2

theorem grid_apply (d : ℝ) (j : Lattice N × Point4) (i : Fin 4) :
    grid d j i = d / N * (liftedSite j i : ℝ) := by
  have hd : d / (N:ℝ) * (N:ℝ) = d := div_mul_cancel₀ _ (by positivity)
  simp only [grid, PiLp.add_apply, PiLp.smul_apply, position, winding, liftedSite,
    smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  linear_combination -(j.2 i : ℝ) * hd

theorem rad_le_grid {d : ℝ} (hd : 0 < d) (j : Lattice N × Point4) :
    d / N * (rad (liftedSite j) : ℝ) ≤ ‖grid d j‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty (α := Fin 4)) (fun i => (liftedSite j i).natAbs)
  have h := PiLp.norm_apply_le (grid d j) i
  rw [grid_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < d / N)] at h
  simpa [rad, hi] using h

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.liftedSite
#print axioms TargetThinPolynomials.liftedSite_injective
#print axioms TargetThinPolynomials.grid
#print axioms TargetThinPolynomials.grid_apply
#print axioms TargetThinPolynomials.rad_le_grid
