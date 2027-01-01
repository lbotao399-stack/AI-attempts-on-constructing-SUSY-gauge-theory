import VacuumShare.Balance

/-! A real measurement on the original lattice. The common subtraction cancels pointwise. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace VacuumShare

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

def fraction (F : CouplingFamily) (i N : ℕ) (x : ℝ) :=
  ZA F x i N / (ZA F x i N + ZP F x i N)

def window (F : CouplingFamily) (C : ℝ) := Icc (F.lo+C) (F.lo+4*C-C)

/-- A lower bound on a bounded integral on the same strip as narrow matching. -/
def Visible (F : CouplingFamily) (d : ℕ) (C : ℝ) : Prop :=
  ∃ η > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ N in atTop, η ≤ ∫ x in window F C, fraction F (i*d) N x

def LateFloor (S : Disk F) (d : ℕ) : Prop :=
  ∃ A : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∃ x ∈ F.I, Real.exp (-(A*S.L (i*d)^4)) ≤ ‖S.FP (i*d) N x‖

theorem frac_bounds (F : CouplingFamily) (i N : ℕ) (x : ℝ) :
    0 < fraction F i N x ∧ fraction F i N x < 1 := by
  have a := (ZA_eq F x i N).1
  have p := magnetic_pos F x i N
  exact ⟨div_pos a (add_pos a p),(div_lt_one (add_pos a p)).mpr (lt_add_of_pos_right _ p)⟩

theorem finite_value (S : Disk F) (i N : ℕ) {x : ℝ} (hx : x ∈ F.I) :
    fraction F i N x = ‖S.F i N x‖ / (‖S.F i N x‖ + ‖S.FP i N x‖) := by
  rw [norm_F hx,norm_FP hx,← mul_add,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

theorem inside (S : Disk F) : MapsTo (fun x : ℝ => (x : ℂ)) F.I (Metric.ball 0 S.R) := by
  intro x hx
  rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (S.lo.trans hx.1)]
  linarith [hx.2,S.hi,S.pos]

theorem frac_cont (size : PartitionSize S) (i N : ℕ) :
    ContinuousOn (fraction F i N) F.I := by
  obtain ⟨_,a⟩ := size
  obtain ⟨h,k,_⟩ := a i N
  have u := (h.continuousOn.comp Complex.continuous_ofReal.continuousOn (inside S)).norm
  have v := (k.continuousOn.comp Complex.continuous_ofReal.continuousOn (inside S)).norm
  exact (u.div (u.add v) (fun _ hx =>
    (add_pos (norm_pos_A (S := S) hx i N) (norm_pos_P (S := S) hx i N)).ne')).congr
      (fun _ hx => finite_value S i N hx)

theorem window_sub (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) : window F C ⊆ F.I :=
  Icc_subset_Icc (le_add_of_nonneg_right hc.le) ((sub_le_self _ hc.le).trans width)

theorem frac_int (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (i N : ℕ) :
    IntegrableOn (fraction F i N) (window F C) :=
  ((frac_cont size i N).mono (window_sub hc width)).integrableOn_Icc

end VacuumShare

#print axioms VacuumShare.frac_bounds
#print axioms VacuumShare.finite_value
#print axioms VacuumShare.inside
#print axioms VacuumShare.frac_cont
#print axioms VacuumShare.window_sub
#print axioms VacuumShare.frac_int
