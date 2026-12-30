import PhysicalSector.Cleared

/-! Remove the site-independent coefficient twice and keep both grids.
These are the positions of Trajectory.pos and Auxiliary.pos respectively. -/
noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag.Energy LatticeDag.Xi
open XuGap.ActualFiniteSU2OverlapU01
namespace PhysicalSector

def gridA (n : ℕ) [NeZero n] (a : ℝ) (f : Test) : Obs n :=
  ∑ x, (a ^ 4 : ℂ) • f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    a * ((coord x (μ - 1)).val - (n : ℝ) / 2)) • LatticeGap.polyAt a (1 : Config n) x plusRaw

def gridP (m : ℕ) [NeZero m] (a : ℝ) (f : Test) : Obs m :=
  ∑ y, (a ^ 4 : ℂ) • f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    a * ((coord y (μ - 1)).val - (m : ℝ))) • Magnetic.polyAt a (1 : Config m) y plusRaw

def gridPair (n m : ℕ) [NeZero n] [NeZero m] (a : ℝ) (f g : Test) : ℂ → ℂ :=
  cleared (gridA n a f) (gridA n a g) (gridP m a f) (gridP m a g)

def gridVac (n m : ℕ) [NeZero n] [NeZero m] (β : ℂ) : ℂ :=
  zA n β ^ 2 * zP m β

theorem grid_entire (n m : ℕ) [NeZero n] [NeZero m] (a : ℝ) (f g : Test) :
    Differentiable ℂ (gridPair n m a f g) ∧ Differentiable ℂ (gridVac n m) :=
  ⟨cleared_entire _ _ _ _, ((actual_derivatives n).1.pow 2).mul (actual_derivatives m).2.1⟩

theorem grid_positive (A B : Geometry) (β : ℝ) (pos : 0 ≤ β) :
    0 < (gridVac A.n B.n β).re ∧ (gridVac A.n B.n β).im = 0 := by
  have a : zA A.n β = ((zA A.n β).re : ℂ) := by
    rw [zA_real]
    exact Complex.ext rfl (XuGap.actualU2_original_denominator_real ⟨A, 1, one_pos, β, pos⟩)
  have p : zP B.n β = ((zP B.n β).re : ℂ) := by
    rw [zP_real]
    exact Complex.ext rfl (vacuum_real _)
  unfold gridVac
  rw [a, p, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact ⟨mul_pos (pow_pos (real_positive A β).1 _) (real_positive B β).2, rfl⟩

theorem grid_identity {P : Programme} (X : Auxiliary P) (i N : ℕ) :
    (X.Z i N : ℂ) ^ 2 * gridPair (P.tr.size i N) (X.size N) (P.tr.a N)
      X.f X.g (P.tr.β i N) =
    zA (P.tr.size i N) (P.tr.β i N) ^ 2 * pairInt X i N := by
  rw [gridPair, ← cleared_scale]
  exact cleared_pair X i N

theorem grid_ratio {P : Programme} (X : Auxiliary P) (i N : ℕ) :
    (X.Z i N)^2 * ((gridPair (P.tr.size i N) (X.size N) (P.tr.a N)
      X.f X.g (P.tr.β i N)).re / (gridVac (P.tr.size i N) (X.size N) (P.tr.β i N)).re) =
    (pairInt X i N).re / (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re := by
  have a : zA (P.tr.size i N) (P.tr.β i N) = ((zA (P.tr.size i N) (P.tr.β i N)).re : ℂ) := by
    rw [zA_real]
    exact Complex.ext rfl (XuGap.actualU2_original_denominator_real
      ⟨P.tr.lattice i N, 1, one_pos, P.tr.β i N, P.tr.β_nonneg i N⟩)
  have h : 0 < (zA (P.tr.size i N) (P.tr.β i N)).re :=
    (real_positive (P.tr.lattice i N) (P.tr.β i N)).1
  have t := congrArg Complex.re (grid_identity X i N)
  rw [a, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at t
  rw [gridVac, a, ← Complex.ofReal_pow, Complex.re_ofReal_mul, zP_real, ← mul_div_assoc, t,
    mul_div_mul_left _ _ (pow_ne_zero _ h.ne')]

#print axioms PhysicalSector.gridA
#print axioms PhysicalSector.gridP
#print axioms PhysicalSector.gridPair
#print axioms PhysicalSector.gridVac
#print axioms PhysicalSector.grid_entire
#print axioms PhysicalSector.grid_positive
#print axioms PhysicalSector.grid_identity
#print axioms PhysicalSector.grid_ratio
end PhysicalSector
