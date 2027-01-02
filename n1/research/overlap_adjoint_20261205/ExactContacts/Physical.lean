import ExactContacts.Singlet

/-!
# Physical powers in the first crossed contact

Both field polynomials use the native `polyAt`. The would-be scalar is
separated from the clover counterterm and the link-dependent error.
-/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace ExactContacts

variable {n : ℕ} [NeZero n] {a : ℝ}

theorem singlet_units (ha : 0 < a) (U : Config n) (x : Site n) (p q : Letter) :
    polyAt a U x (singlet p q) =
      ((a ^ (-((p.weight : ℝ) + q.weight) / 2) : ℝ) : ℂ) •
        FreeAlgebra.lift ℂ (factorAt U x) (singlet p q) := by
  simp only [polyAt, singlet, map_sum, map_mul, FreeAlgebra.lift_ι_apply, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add ha, Finset.smul_sum]
  rw [show -((p.weight : ℝ) + q.weight) / 2 = -(q.weight : ℝ) / 2 + -(p.weight : ℝ) / 2 by ring]

theorem crossed_units (ha : 0 < a) (U : Config n) (x : Site n) (μ ν α β : Fin 4) :
    polyAt a U x (crossedField μ ν α β) =
      ((a ^ (-7 : ℝ) : ℝ) : ℂ) • FreeAlgebra.lift ℂ (factorAt U x) (crossedField μ ν α β) := by
  unfold crossedField
  rw [singlet_units ha]
  norm_num [Letter.weight]

theorem square_units (ha : 0 < a) (U : Config n) (x : Site n) (μ ν : Fin 4) :
    polyAt a U x (gaugeSquare μ ν) =
      (((a ^ (-4 : ℝ) : ℝ) : ℂ) * ((∑ i, curvatureCoord U x μ ν i ^ 2 : ℝ) : ℂ)) •
        (1 : Obs n) := by
  rw [gaugeSquare, singlet_units ha]
  change _ • FreeAlgebra.lift ℂ (factorAt U x) (gaugeSquare μ ν) = _
  rw [square_lattice, smul_smul]
  norm_num [Letter.weight]

/-- The original singlet and the nonconstant weight-eight subtraction. -/
def adjusted (a : ℝ) (μ ν α β : Fin 4) : Raw :=
  crossedField μ ν α β +
    (((a ^ (-3 : ℝ) : ℝ) : ℂ) * chargeSpin α β / 4) • gaugeSquare μ ν

theorem adjusted_dim (a : ℝ) (μ ν α β : Fin 4) :
    adjusted a μ ν α β ∈ polyDim 14 := by
  exact add_mem (crossed_dim _ _ _ _) (Submodule.smul_mem _ _
    (singlet_dim _ _ (by simp [Letter.weight])))

theorem ordered_singlet (hn : 4 ≤ n) (ha : 0 < a) (U : Config n) (x : Site n)
    {μ ν : Fin 4} (d : μ ≠ ν) (α β : Fin 4) :
    wick (fun _ => true) (charge (n := n)) (polyAt a U x (crossedField μ ν α β)) =
      polyAt a U x (crossedField μ ν α β) -
        (((a ^ (-7 : ℝ) : ℝ) : ℂ) * ((3/4 : ℂ) - (fourFaces U x μ ν : ℂ) / 16) *
          chargeSpin α β) • (1 : Obs n) := by
  rw [crossed_units ha, map_smul, wick_site, crossed_lattice hn U x d, map_sub,
    map_smul, map_one, smul_sub, smul_smul, mul_assoc]

theorem ordered_clover (hn : 4 ≤ n) (ha : 0 < a) (U : Config n) (x : Site n)
    {μ ν : Fin 4} (d : μ ≠ ν) (α β : Fin 4) :
    wick (fun _ => true) (charge (n := n)) (polyAt a U x (crossedField μ ν α β)) =
      polyAt a U x (adjusted a μ ν α β) -
        (((a ^ (-7 : ℝ) : ℝ) : ℂ) * (3/4 : ℂ) * chargeSpin α β) • (1 : Obs n) +
        (((a ^ (-7 : ℝ) : ℝ) : ℂ) * (scatter U x μ ν : ℂ) / 16 * chargeSpin α β) •
          (1 : Obs n) := by
  have scale : ((a ^ (-7 : ℝ) : ℝ) : ℂ) =
      ((a ^ (-3 : ℝ) : ℝ) : ℂ) * ((a ^ (-4 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add ha]
    norm_num
  rw [ordered_singlet hn ha U x d, adjusted, map_add, map_smul, square_units ha, smul_smul,
    four_decomposition, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, scale]
  simp only [sub_eq_add_neg, ← neg_smul, add_assoc, ← add_smul]
  congr 2
  ring

end ExactContacts
