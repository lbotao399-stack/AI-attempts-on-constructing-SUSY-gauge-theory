import ExactContacts.VacuumSquare
import ExactContacts.KernelWeight

/-!
# The complementary determinant with the original orientation

No sign choice from an absolute determinant is postulated.
Strict positivity follows from the positive-mass orientation
before taking either limit.
-/

noncomputable section
open Filter Topology
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open Recon.Flux
open scoped ComplexOrder

def magnitude (D : Op n) := Real.sqrt ‖D.det‖

def complement (D : Op n) := magnitude (D + zeroProjection D)

omit [NeZero n] in
theorem positive_complement {D : Op n} (r : Reachable D) : 0 < complement D :=
  Real.sqrt_pos.mpr (norm_pos_iff.mpr (by simpa only [deformed_zero] using nonzero_near r.cross))

omit [NeZero n] in
theorem magnitude_cont (D : Op n) : Continuous (fun m : ℝ => magnitude (deformed D m)) :=
  (deformed_cont D).matrix_det.norm.sqrt

variable (b : Geometry) {β : ℝ} {U : Config b.n} (h : Magnetic.gaugeDensity β U ≠ 0)
include h

theorem mass_value {m : ℝ} (p : 0 < m) (v : m ≤ 1) :
    gaussian (charge * deformed (Magnetic.overlap U) m) 1 =
      (magnitude (deformed (Magnetic.overlap U) m) : ℂ) := by
  have e := mass_sign b h p v
  rw [gaussian_empty,deform_eq] at e ⊢
  change vac U m = _
  change 0 < vac U m at e
  have a := Complex.pos_iff.mp e
  have q : vac U m = ((vac U m).re : ℂ) := Complex.ext rfl a.2.symm
  have f : (vac U m).re = ‖vac U m‖ := by
    conv_rhs => rw [q,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a.1]
  rw [magnitude,← deform_eq,← vacuum_square b h p v,norm_pow,Real.sqrt_sq (norm_nonneg _),
    ← f]
  exact q

theorem empty_value :
    gaussian (charge * Magnetic.overlap U) 1 = (magnitude (Magnetic.overlap U) : ℂ) := by
  have f := (continuous_mass (Magnetic.overlap U) 1).tendsto (0:ℝ)
  have g := (Complex.continuous_ofReal.comp (magnitude_cont (Magnetic.overlap U))).tendsto (0:ℝ)
  simp only [deformed_zero,Function.comp_apply] at f g
  refine tendsto_nhds_unique ((f.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).congr'
    ?_) (g.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (0:ℝ) < 1 by norm_num))] with m p v
  exact mass_value b h p (le_of_lt v)

theorem four_mass (a : nullity (Magnetic.overlap U) = 4)
    {m : ℝ} (p : 0 < m) (v : m ≤ 1) :
    gaussian (charge * deformed (Magnetic.overlap U) m) 1 =
      (m:ℂ)^2 * (magnitude (deformed
        (Magnetic.overlap U + zeroProjection (Magnetic.overlap U)) m) : ℂ) := by
  rw [mass_value b h p v,magnitude,mass_power,a,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos p,Real.sqrt_mul (norm_nonneg _),show m^4 = (m^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _),Complex.ofReal_mul,Complex.ofReal_pow,mul_comm]
  rfl

end ExactContacts.Marked
