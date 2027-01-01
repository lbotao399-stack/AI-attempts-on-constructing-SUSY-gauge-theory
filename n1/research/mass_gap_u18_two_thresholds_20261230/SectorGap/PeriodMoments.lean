import SectorGap.PeriodSigns
import SectorGap.PeriodBound
import SectorGap.Magnetic

/-!
# Four real sign tests for a complex periodic word

Keep both finite grids and the original centering on A. The only
vacuum input used to divide is the finite magnetic sign. Each sign is
certified by two finite lists of moments at gauge coupling zero.
-/

noncomputable section
namespace SectorGap.PeriodBaire
open MeasureTheory GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi
open XuGap.ActualFiniteSU2OverlapU01

variable {P : Programme} (X : Auxiliary P) (l : Word Label) (R : ℝ) (i N : ℕ)

def shifted (a : ℂ) : Config (X.size N) → Obs (X.size N) :=
  (R : ℂ) • (fun _ : Config (X.size N) => (1 : Obs (X.size N))) + a • Periodic.wordObs X i N l

theorem shifted_good (a : ℂ) : shifted X l R i N a ∈ Compact.Good (X.size N) :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (Compact.good_const 1))
    (Submodule.smul_mem _ _ (Periodic.good_word X i N l))

theorem shifted_mean (a : ℂ) :
    Magnetic.expect (P.tr.β i N) 0 (shifted X l R i N a) =
      (R : ℂ) + a * X.corr i N l := by
  have eq : (partition X i N : ℂ) = Magnetic.vacuum (X.size N) (P.tr.β i N) 0 :=
    Complex.ext rfl (by simp [vacuum_real])
  have h : Magnetic.vacuum (X.size N) (P.tr.β i N) 0 ≠ 0 := by
    rw [← eq]
    exact Complex.ofReal_ne_zero.mpr (magnetic X i N).ne'
  unfold shifted
  rw [Periodic.expect_add _ _ (Submodule.smul_mem _ _ (Compact.good_const 1))
    (Submodule.smul_mem _ _ (Periodic.good_word X i N l)),
    Periodic.expect_smul, Periodic.expect_smul, Magnetic.expect_one _ _ h, mul_one]
  rfl

def Certified (a : ℂ) : Prop :=
  ∃ r ∈ Set.Ioc (0:ℝ) 1, 0 < (Gauge.tilt (X.size N) (P.tr.β i N)).discount
    (linkMeasure (X.size N)) (Gauge.base (shifted X l R i N a)) r

theorem certified_iff (a : ℂ) :
    Certified X l R i N a ↔ 0 < R + (a * X.corr i N l).re := by
  have eq : (partition X i N : ℂ) = Magnetic.vacuum (X.size N) (P.tr.β i N) 0 :=
    Complex.ext rfl (by simp [vacuum_real])
  have q := congrArg Complex.re (shifted_mean X l R i N a)
  rw [Magnetic.expect, ← eq, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re] at q
  unfold Certified
  rw [← (Gauge.tilt (X.size N) (P.tr.β i N)).sign
    (Gauge.base_integrable (shifted_good X l R i N a)),
    Gauge.reference (shifted_good X l R i N a), ← q,
    div_pos_iff_of_pos_right (magnetic X i N)]

def Four : Prop :=
  Certified X l R i N 1 ∧ Certified X l R i N (-1) ∧
  Certified X l R i N Complex.I ∧ Certified X l R i N (-Complex.I)

theorem four_iff : Four X l R i N ↔ |(X.corr i N l).re| < R ∧ |(X.corr i N l).im| < R :=
  four (certified_iff X l R i N)

#print axioms SectorGap.PeriodBaire.shifted_good
#print axioms SectorGap.PeriodBaire.shifted_mean
#print axioms SectorGap.PeriodBaire.certified_iff
#print axioms SectorGap.PeriodBaire.four_iff
end SectorGap.PeriodBaire
