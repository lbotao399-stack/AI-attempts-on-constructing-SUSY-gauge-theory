import TargetThinPolynomials.Options

/-! Maximum norm counting in the four-dimensional winding lattice. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
abbrev Point4 := Fin 4 → ℤ

def rad (z : Point4) : ℕ := Finset.univ.sup fun i => (z i).natAbs

def cube (n : ℕ) : Finset Point4 :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

theorem mem_cube {z : Point4} {n : ℕ} : z ∈ cube n ↔ rad z ≤ n := by
  simp only [cube, rad, Fintype.mem_piFinset, Finset.mem_Icc, Finset.sup_le_iff,
    Finset.mem_univ, forall_const]
  exact forall_congr' fun i => by omega

theorem card_cube (n : ℕ) : ((cube n).card : ℝ) = (2 * (n : ℝ) + 1)^4 := by
  have e : (Finset.Icc (-(n : ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc]; omega
  simp [cube, Fintype.card_piFinset, e]

theorem cube_step (n : ℕ) : cube n ⊆ cube (n+1) :=
  fun _ h => mem_cube.mpr ((mem_cube.mp h).trans (Nat.le_succ n))

theorem shell_card (n : ℕ) :
    (((cube (n+1) \ cube n).card : ℕ) : ℝ) ≤ 80 * ((n:ℝ)+1)^3 := by
  rw [Finset.card_sdiff_of_subset (cube_step n),
    Nat.cast_sub (Finset.card_le_card (cube_step n)), card_cube, card_cube, Nat.cast_succ]
  have h : (0:ℝ) ≤ 16 * n^3 + 48 * (n:ℝ)^2 + 32 * n := by positivity
  linarith only [h]

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.Point4
#print axioms TargetThinPolynomials.rad
#print axioms TargetThinPolynomials.cube
#print axioms TargetThinPolynomials.mem_cube
#print axioms TargetThinPolynomials.card_cube
#print axioms TargetThinPolynomials.cube_step
#print axioms TargetThinPolynomials.shell_card
