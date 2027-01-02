import SelectedSector.AnchoredFamily
import SelectedSector.BareAnalytic
import LatticeDag.Split.Partition

/-! The two partition functions of the merged energy statement, using
the same fitted coupling and the same scalar on the whole disk. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit

open ActualFiniteSU2OverlapU01 ActualU03TrajectoryPacket948
variable {tr : Trajectory} (A : FitInterval tr)

theorem FitInterval.vacuumA (i N : ℕ) {δ : ℝ} (h : δ ∈ A.family.I) :
    zA (tr.size i N) (fitReading (A.pack i N) (Fin.last N) A.κ δ) =
      (ZA A.family δ i N : ℂ) := by
  rw [A.agree i N δ h,zA_real,(ZA_eq A.family δ i N).2]
  have hr : (denominator (n := tr.size i N) ((A.family.tr δ).β i N) 0).im = 0 :=
    actualU2_original_denominator_real
      ⟨tr.lattice i N,1,one_pos,(A.family.tr δ).β i N,(A.family.tr δ).β_nonneg i N⟩
  exact Complex.ext rfl hr

theorem FitInterval.vacuumP (i N : ℕ) {δ : ℝ} (h : δ ∈ A.family.I) :
    zP (tr.size i N) (fitReading (A.pack i N) (Fin.last N) A.κ δ) =
      (ZP A.family δ i N : ℂ) := by
  rw [A.agree i N δ h,zP_real]
  exact Complex.ext rfl (LatticeDag.Xi.vacuum_real (n := tr.size i N) _)

variable {R : ℝ} (hR : 0 < R) (hl : 0 ≤ A.lo) (hu : A.hi ≤ R/8)
    (W : ℕ → ℕ → ℂ → ℂ) (hw : ∀ i N, ∀ δ ∈ Icc A.lo A.hi, (W i N δ).im = 0)

def FitInterval.disk : Disk A.family where
  R := R
  pos := hR
  lo := hl
  hi := hu
  w δ i N := (W i N δ).re
  b i N := fitReading (A.pack i N) (Fin.last N) A.κ
  F i N z := Complex.exp (-W i N z) * zA (tr.size i N)
    (fitReading (A.pack i N) (Fin.last N) A.κ z)
  FP i N z := Complex.exp (-W i N z) * zP (tr.size i N)
    (fitReading (A.pack i N) (Fin.last N) A.κ z)
  F_eq i N δ h := by
    have he : W i N δ = ((W i N δ).re : ℂ) := Complex.ext rfl (hw i N δ h)
    rw [A.vacuumA _ _ h,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,← he]
  FP_eq i N δ h := by
    have he : W i N δ = ((W i N δ).re : ℂ) := Complex.ext rfl (hw i N δ h)
    rw [A.vacuumP _ _ h,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,← he]
  b_eq := A.agree

theorem FitInterval.formulas (hol : ∀ i N, DifferentiableOn ℂ (W i N) (Metric.ball 0 R)) :
    Formulas (A.disk hR hl hu W hw) W where
  W_eq i N δ h := Complex.ext rfl (hw i N δ h)
  W_hol := hol
  F_def _ _ _ := rfl
  FP_def _ _ _ := rfl

theorem FitInterval.couplingRate (hr : ∀ i N, R ≤ (A.pack i N).r 0 / 8) :
    CouplingRate (A.disk hR hl hu W hw) :=
  coupling_rate (A.disk hR hl hu W hw) A.pack A.κ A.agree hr

#print axioms XuGap.SelectedSector.FitInterval.vacuumA
#print axioms XuGap.SelectedSector.FitInterval.vacuumP
#print axioms XuGap.SelectedSector.FitInterval.disk
#print axioms XuGap.SelectedSector.FitInterval.formulas
#print axioms XuGap.SelectedSector.FitInterval.couplingRate
end XuGap.SelectedSector
