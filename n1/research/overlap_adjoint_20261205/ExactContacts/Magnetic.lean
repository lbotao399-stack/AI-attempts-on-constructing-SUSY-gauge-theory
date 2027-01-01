import ExactContacts.FourModes
import ExactContacts.GaussianLimit
import MagneticVacuum.Endpoint

/-!
# The massless selection rule and sign for the magnetic Wilson kernel

The only restriction on a link field is nonvanishing of the actual
one-flux gauge density. The auxiliary positive mass is taken to zero
in the unnormalized polynomial at this single configuration.
-/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open scoped ComplexOrder Matrix.L2OpNorm
open Recon.Flux
open XuGap.ActualU2PfaffianReal

variable {β : ℝ} {U : Config n} (g : Magnetic.gaugeDensity β U ≠ 0)

theorem deform_eq (U : Config n) (m : ℝ) :
    deformed (Magnetic.overlap U) m = Magnetic.massive U m := by
  unfold deformed Magnetic.massive
  push_cast
  module

theorem majorana_zero (U : Config n) :
    Magnetic.majorana U 0 = charge * Magnetic.overlap U := by
  simp [Magnetic.majorana,Magnetic.massive]

include g

theorem magnetic_gw : GW (Magnetic.overlap U) chir := by
  obtain ⟨s,t⟩ := fluxUnitary n β U g
  exact gw_of_cross ((majorana_zero U) ▸ MagneticVacuum.skew_at g 0)
    (sign_cross s t rfl) (sign_chiral s rfl)

theorem massive_unit {m : ℝ} (p : 0 < m) (q : m ≤ 1) :
    IsUnit (deformed (Magnetic.overlap U) m) := by
  have e : deformed (Magnetic.overlap U) m =
      1 - ((1-m : ℝ) : ℂ) • (1 - Magnetic.overlap U) := by
    unfold deformed
    push_cast
    module
  rw [e]
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr q)]
  exact (mul_le_mul_of_nonneg_left (complement_norm fluxUnitary g)
    (sub_nonneg.mpr q)).trans_lt (by linarith)

theorem massive_resolvent {m : ℝ} (p : 0 < m) (q : m ≤ 1) :
    ∃ F : Op n, Resolvent (Magnetic.overlap U) F m := by
  obtain ⟨s,t⟩ := fluxUnitary n β U g
  refine ⟨(deformed (Magnetic.overlap U) m)⁻¹,sign_cross s t rfl,
    sign_chiral s rfl,?_,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (massive_unit g p q))⟩
  rw [deform_eq]
  exact MagneticVacuum.skew_at g _

omit g in
theorem mass_sign (b : Geometry) {U : Config b.n} (h : Magnetic.gaugeDensity β U ≠ 0)
    {m : ℝ} (p : 0 < m) (q : m ≤ 1) :
    0 < gaussian (charge * deformed (Magnetic.overlap U) m) 1 := by
  rw [gaussian_empty,deform_eq]
  change 0 < vac U m
  have hc := XuGap.ActualU2ChargeOrientation.actual_reference_charge_positive b
  have hn : pfaffianOrdered (slotCount b.n) (orderedMatrix (charge (n := b.n))) ≠ 0 :=
    fun t => by simp [t] at hc
  refine Complex.pos_iff.mpr ⟨?_,(vac_im h m).symm⟩
  have hc' := Complex.continuous_re.comp (vac_continuous U)
  have e : 0 < (vac U 1).re := by simpa [vac,Magnetic.majorana,Magnetic.massive] using hc
  exact real_interval_positive _ hc' e
    (fun s a r z => vac_ne fluxUnitary fluxBilinear h a r hn (Complex.ext z (vac_im h s))) m p q

omit g in
theorem magnetic_nonneg (b : Geometry) {U : Config b.n} (h : Magnetic.gaugeDensity β U ≠ 0)
    {x y : Point b.n} (d : x ≠ y) :
    0 ≤ gaussian (charge * Magnetic.overlap U) (mark x * mark y) :=
  positive_limit _ (fun _ p q => massive_resolvent h p q) (fun _ p q => (mass_sign b h p q).le) d

omit g in
theorem magnetic_pos_iff (b : Geometry) {U : Config b.n} (h : Magnetic.gaugeDensity β U ≠ 0)
    {x y : Point b.n} (d : x ≠ y) :
    0 < gaussian (charge * Magnetic.overlap U) (mark x * mark y) ↔
      Active (Magnetic.overlap U) x y :=
  (lt_iff_le_and_ne.trans (and_iff_right (magnetic_nonneg b h d))).trans
    (ne_comm.trans (four_iff (magnetic_gw h) d))

end ExactContacts.Marked
