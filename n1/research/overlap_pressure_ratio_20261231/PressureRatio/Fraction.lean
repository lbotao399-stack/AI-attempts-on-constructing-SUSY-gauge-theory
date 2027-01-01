import PressureRatio.Weights

/-! A bounded integral in the original finite vacuum units. The tilt is real and the subtraction is common. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace PressureRatio

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

variable {u : ℕ → ℝ}

def vol (S : Disk F) (d i : ℕ) := S.L (i*d)^4

def part (F : CouplingFamily) (t : ℝ) (i N : ℕ) (x : ℝ) :=
  ZA F x i N / (ZA F x i N + t * ZP F x i N)

def Comparison (S : Disk F) (d : ℕ) (C : ℝ) (u : ℕ → ℝ) : Prop :=
  Light (vol S d) u ∧ ∃ η > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    η ≤ ∫ x in window F C, part F (u i) (i*d) N x

def AtScaleSign (S : Disk F) (d : ℕ) (C : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ Ioo F.lo (F.lo+4*C), ∀ c, StrictMono c →
    ∀ H r e, LimitsAt S x (i*d) c H r e → H ≤ B → -e ≤ ε*(1+u i*r)

theorem part_bounds (F : CouplingFamily) {t : ℝ} (p : 0 < t) (i N : ℕ) (x : ℝ) :
    0 < part F t i N x ∧ part F t i N x < 1 := by
  have a := (ZA_eq F x i N).1
  have k := mul_pos p (magnetic_pos F x i N)
  exact ⟨div_pos a (add_pos a k),(div_lt_one (add_pos a k)).mpr (lt_add_of_pos_right _ k)⟩

theorem part_value (S : Disk F) (t : ℝ) (i N : ℕ) {x : ℝ} (hx : x ∈ F.I) :
    part F t i N x = ‖S.F i N x‖ / (‖S.F i N x‖ + t * ‖S.FP i N x‖) := by
  rw [norm_F hx,norm_FP hx,mul_left_comm t,← mul_add,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

theorem part_int (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    {t : ℝ} (p : 0 < t) (i N : ℕ) : IntegrableOn (part F t i N) (window F C) := by
  obtain ⟨_,a⟩ := size
  obtain ⟨h,k,_⟩ := a i N
  have m := (h.continuousOn.comp Complex.continuous_ofReal.continuousOn (inside S)).norm
  have v := (k.continuousOn.comp Complex.continuous_ofReal.continuousOn (inside S)).norm
  have c : ContinuousOn (part F t i N) F.I :=
    (m.div (m.add ((continuousOn_const (c := t)).mul v)) (fun _ hx =>
      (add_pos (norm_pos_A (S := S) hx i N) (mul_pos p (norm_pos_P (S := S) hx i N))).ne')).congr
        (fun _ hx => part_value S t i N hx)
  exact (c.mono (window_sub hc width)).integrableOn_Icc

end PressureRatio

#print axioms PressureRatio.part_bounds
#print axioms PressureRatio.part_value
#print axioms PressureRatio.part_int
