import PhysicalSector.Prices

/-! Both normalized functions on the disk are made from the actual
finite measures using one bare coupling and one scalar. -/
noncomputable section
open Filter Set LatticeGap LatticeDag.Energy
open XuGap.ActualFiniteSU2OverlapU01
namespace PhysicalSector

theorem same_sizes {m n : ℕ} [NeZero m] [NeZero n] (e : m = n) :
    zA m = zA n ∧ zP m = zP n := by
  subst n
  exact ⟨rfl, rfl⟩

variable {fam : CouplingFamily}

theorem actual_real (fam : CouplingFamily) (x : ℝ) (i N : ℕ) :
    zA ((fam.tr fam.lo).size i N) ((fam.tr x).β i N) = ZA fam x i N ∧
    zP ((fam.tr fam.lo).size i N) ((fam.tr x).β i N) = ZP fam x i N := by
  obtain ⟨h, k⟩ := same_sizes (size_common fam fam.lo x i N)
  rw [h, k, zA_real, zP_real, (ZA_eq fam x i N).2]
  exact ⟨Complex.ext rfl (XuGap.actualU2_original_denominator_real
    ⟨(fam.tr x).lattice i N, 1, one_pos, (fam.tr x).β i N, (fam.tr x).β_nonneg i N⟩),
    Complex.ext rfl (LatticeDag.Xi.vacuum_real _)⟩

structure Bare (fam : CouplingFamily) where
  R : ℝ
  pos : 0 < R
  lo : 0 ≤ fam.lo
  hi : fam.hi ≤ R / 8
  W : ℕ → ℕ → ℂ → ℂ
  b : ℕ → ℕ → ℂ → ℂ
  real : ∀ i N, ∀ x ∈ fam.I, (W i N x).im = 0
  hol : ∀ i N, DifferentiableOn ℂ (W i N) (Metric.ball 0 R)
  bare : ∀ i N, ∀ x ∈ fam.I, b i N x = ((fam.tr x).β i N : ℂ)

def Bare.disk (u : Bare fam) : Disk fam where
  R := u.R
  pos := u.pos
  lo := u.lo
  hi := u.hi
  w x i N := (u.W i N x).re
  F i N z := Complex.exp (-u.W i N z) * zA ((fam.tr fam.lo).size i N) (u.b i N z)
  FP i N z := Complex.exp (-u.W i N z) * zP ((fam.tr fam.lo).size i N) (u.b i N z)
  b := u.b
  F_eq i N x hx := by
    rw [u.bare i N x hx, (actual_real fam x i N).1, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_neg, show ((u.W i N x).re : ℂ) = u.W i N x from
        Complex.ext rfl (u.real i N x hx).symm]
  FP_eq i N x hx := by
    rw [u.bare i N x hx, (actual_real fam x i N).2, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_neg, show ((u.W i N x).re : ℂ) = u.W i N x from
        Complex.ext rfl (u.real i N x hx).symm]
  b_eq := u.bare

theorem Bare.formulas (u : Bare fam) : Formulas u.disk u.W :=
  ⟨fun i N x hx => Complex.ext rfl (u.real i N x hx), u.hol, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

#print axioms PhysicalSector.same_sizes
#print axioms PhysicalSector.actual_real
#print axioms PhysicalSector.Bare
#print axioms PhysicalSector.Bare.disk
#print axioms PhysicalSector.Bare.formulas
end PhysicalSector
