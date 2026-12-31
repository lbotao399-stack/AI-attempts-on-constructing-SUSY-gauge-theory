import SeaChiral.Divisor

/-! Each height can carry its own ordered mass mesh and its own bounded observation. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy

theorem change_divisor (r : FixedRegulator) {t H : ℝ} (hu : t ≤ 1) (v : ℝ → ℂ)
    (N : ℕ) (q : ℕ → ℝ) (ord : Monotone q) (a : 0 ≤ q 0) (b : q N ≤ t)
    (hv : ∀ m ∈ Set.Icc 0 t, ‖v m‖ ≤ H) :
    length (fun m => (factorAt r m : ℂ) * v m) N q ≤
    length v N q + increment r 0 t * H := by
  have p := ord (Nat.zero_le N)
  have n := (norm_nonneg _).trans (hv _ ⟨a,p.trans b⟩)
  have s (i : ℕ) (hi : i ∈ Finset.range N) :
      ‖(factorAt r (q (i+1)) : ℂ) * v (q (i+1)) - (factorAt r (q i) : ℂ) * v (q i)‖ ≤
      ‖v (q (i+1)) - v (q i)‖ + (factorAt r (q i) - factorAt r (q (i+1))) * H := by
    have h := (ord (show i+1 ≤ N from Finset.mem_range.mp hi)).trans b
    have f := factors r (a.trans (ord (Nat.zero_le i))) (ord (Nat.le_succ i)) h hu
    apply (one_step f.1 f.2.1 f.2.2.1 _ _).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hv _ ⟨a.trans (ord (Nat.zero_le _)),h⟩) (sub_nonneg.mpr f.2.1))
  apply (Finset.sum_le_sum s).trans
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_range_sub' (fun i => factorAt r (q i))]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (endpoint_tax r a p b hu) n)

#print axioms XuGap.SeaChiral.change_divisor

end XuGap.SeaChiral
