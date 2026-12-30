import PhysicalSector.Interval
import PhysicalSector.Windows

/-! Compare the fixed magnetic box with a member of the energy family.
The scalar is that of A per site, evaluated on the number of sites of P.
Compare Twisted pair §1, gap_twisted_pair_dec27.md. -/
noncomputable section
open Filter Set LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Energy
namespace PhysicalSector

variable {fam : CouplingFamily} {P : Programme} {X : Auxiliary P} {u : Bare fam}
    {w : ℕ → ℕ → ℝ} {c : ℕ → ℕ} {j l k K : ℕ} {C₁ : ℝ}

def smallScalar (X : Auxiliary P) (w : ℕ → ℕ → ℝ) (i N : ℕ) : ℝ :=
  w i N / (P.tr.size i N : ℝ)^4 * (X.size N : ℝ)^4

theorem volume_scalar (X : Auxiliary P) (w : ℕ → ℕ → ℝ) (i N : ℕ) :
    smallScalar X w i N = w i N * (X.d / P.tr.side i)^4 := by
  have e : (X.size N : ℝ) / P.tr.size i N = X.d / P.tr.side i := by
    rw [← X.lattice_side N, ← P.tr.lattice_side i N]
    exact (mul_div_mul_right _ _ (P.tr.a_pos N).ne').symm
  rw [smallScalar, ← e, div_pow]
  ring

def smallVacuum (X : Auxiliary P) (w : ℕ → ℕ → ℝ) (i N : ℕ) : ℝ :=
  Real.exp (-smallScalar X w i N) * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re

/-- The endpoints refer to the same number of sites. The scalar comparison
is needed only where the two bare numbers agree. -/
def SmallMatch (X : Auxiliary P) (w : ℕ → ℕ → ℝ) (u : Bare fam) (c : ℕ → ℕ) (k : ℕ) : Prop :=
  X.d = 3^k ∧ ∃ D : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    (fam.tr fam.lo).β k (c N) ≤ P.tr.β i N ∧ P.tr.β i N ≤ (fam.tr fam.hi).β k (c N) ∧
    ∀ y ∈ fam.I, (fam.tr y).β k (c N) = P.tr.β i N →
      |u.disk.w y k (c N) - smallScalar X w i N| ≤ D

theorem small_equal (X : Auxiliary P) (lat : Lattices fam j l)
    (spacing : ∀ N, P.tr.a N = (fam.tr fam.lo).a (c N)) (side : X.d = 3^k)
    (N : ℕ) (y : ℝ) :
    X.size N = (fam.tr y).size k (c N) := by
  have a := X.lattice_side N
  have b := (fam.tr y).lattice_side k (c N)
  rw [spacing, side] at a
  rw [fam.a_common y fam.lo, fam.side_common y fam.lo, lat.side] at b
  have e := mul_right_cancel₀ ((fam.tr fam.lo).a_pos (c N)).ne' (a.trans b.symm)
  exact_mod_cast e

theorem small_change (lat : Lattices fam j l)
    (spacing : ∀ N, P.tr.a N = (fam.tr fam.lo).a (c N))
    (rate : CouplingRate u.disk) (h : SmallMatch X w u c k) :
    ∃ D : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∃! y : ℝ,
      y ∈ fam.I ∧ (fam.tr y).β k (c N) = P.tr.β i N ∧
      |u.disk.w y k (c N) - smallScalar X w i N| ≤ D ∧
      smallVacuum X w i N = Real.exp (u.disk.w y k (c N) - smallScalar X w i N) *
        (Real.exp (-u.disk.w y k (c N)) * ZP fam y k (c N)) := by
  obtain ⟨side, D, h⟩ := h
  refine ⟨D, ?_⟩
  filter_upwards [h] with i hi
  filter_upwards [hi] with N ⟨a,b,t⟩
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc fam.lt.le (bare_continuous u rate k (c N))
    (show P.tr.β i N ∈ Icc _ _ from ⟨a,b⟩)
  refine ⟨y, ⟨hy, e, t y hy e, ?_⟩, fun y' m =>
    (bare_strict fam k (c N)).injOn m.1 hy (m.2.1.trans e.symm)⟩
  have eq : (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re = ZP fam y k (c N) := by
    have z := (same_sizes (small_equal X lat spacing side N y)).2
    have g := congrFun z (P.tr.β i N : ℂ)
    rw [zP_real, ← e, zP_real] at g
    rw [← e, g]; rfl
  rw [smallVacuum, eq, ← mul_assoc, ← Real.exp_add, sub_add_eq_add_sub, add_neg_cancel, zero_sub]

#print axioms PhysicalSector.smallScalar
#print axioms PhysicalSector.volume_scalar
#print axioms PhysicalSector.smallVacuum
#print axioms PhysicalSector.SmallMatch
#print axioms PhysicalSector.small_equal
#print axioms PhysicalSector.small_change
end PhysicalSector
