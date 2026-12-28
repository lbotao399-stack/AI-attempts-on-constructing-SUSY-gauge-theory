import XuGap.MajoranaMass
import XuGap.ChargeOrientation

/-!
# The sign of the massless Majorana polynomial

The nonsingular path uses 0 < m ≤ 1. At m = 0 the polynomial,
including its orientation and square, is obtained by closure.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap

variable {n : ℕ} [NeZero n] {U : BoxGauge n} {β m : ℝ}

def majoranaPf (U : BoxGauge n) (m : ℝ) : ℂ := orientedPf (majoranaMatrix U m)

theorem majoranaPf_real (U : BoxGauge n) (m : ℝ) :
    ((majoranaPf U m).re : ℂ) = majoranaPf U m := by
  apply Complex.conj_eq_iff_re.mp
  rw [majoranaPf, orientedPf_conj, majoranaMatrix_conjugate, orientedPf_congruence,
    spinReal_det, mul_one]

theorem majoranaPf_continuous : Continuous (fun p : BoxGauge n × ℝ => majoranaPf p.1 p.2) :=
  orientedPf_continuous.comp majoranaMatrix_continuous

theorem continuous_slice_mass {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] (f : X → Y → T) (hf : Continuous (fun p : X × Y => f p.1 p.2))
    (x : X) : Continuous (f x) :=
  hf.comp ((continuous_const (y := x)).prodMk continuous_id)

theorem continuous_slice_link {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] (f : X → Y → T) (hf : Continuous (fun p : X × Y => f p.1 p.2))
    (y : Y) : Continuous (fun x => f x y) :=
  hf.comp (continuous_id.prodMk (continuous_const (y := y)))

theorem majoranaPf_mass_continuous (U : BoxGauge n) : Continuous (majoranaPf U) :=
  continuous_slice_mass majoranaPf majoranaPf_continuous U

theorem majoranaPf_link_continuous (m : ℝ) : Continuous (fun U : BoxGauge n => majoranaPf U m) :=
  continuous_slice_link majoranaPf majoranaPf_continuous m

theorem majoranaPf_one (hn : Even n) (U : BoxGauge n) : majoranaPf U 1 = 1 := by
  rw [majoranaPf, majoranaMatrix, massiveOverlap_one, mul_one, orientedPf_charge_even hn]

theorem majoranaPf_square_pos_mass (hn : Even n) (hU : U ∈ gaugeRegion n β)
    (hm : m ∈ Set.Ioc (0 : ℝ) 1) :
    majoranaPf U m ^ 2 = (massiveOverlap U m).det := by
  obtain ⟨R,_,he,hc⟩ := massiveOverlap_congruence hU hm
  rw [majoranaPf, ← hc, orientedPf_congruence, orientedPf_charge_even hn, one_mul,
    ← he, det_mul, pow_two]

theorem majoranaPf_pos_mass (hn : Even n) (hU : U ∈ gaugeRegion n β)
    (hm : m ∈ Set.Ioc (0 : ℝ) 1) : 0 < (majoranaPf U m).re := by
  by_contra! hneg
  have hf : Continuous (fun a => (majoranaPf U a).re) :=
    Complex.continuous_re.comp (majoranaPf_mass_continuous U)
  have hz : (0 : ℝ) ∈ Set.Icc (majoranaPf U m).re (majoranaPf U 1).re :=
    ⟨hneg, by simp [majoranaPf_one hn]⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hm.2 hf.continuousOn hz
  have hm' : a ∈ Set.Ioc (0 : ℝ) 1 := ⟨hm.1.trans_le ha.1,ha.2⟩
  apply massiveOverlap_regular hU hm'
  change (majoranaPf U a).re = 0 at he
  rw [← majoranaPf_square_pos_mass hn hU hm', ← majoranaPf_real, he]
  norm_num

theorem majoranaPf_square (hn : Even n) (hU : U ∈ gaugeRegion n β)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    majoranaPf U m ^ 2 = (massiveOverlap U m).det := by
  have hc : Continuous (fun a => (massiveOverlap U a).det) :=
    (continuous_slice_mass massiveOverlap massiveOverlap_continuous U).matrix_det
  have hh := isClosed_eq ((majoranaPf_mass_continuous U).pow 2) hc
  rw [← closure_Ioc zero_ne_one] at hm
  exact closure_minimal (fun _ ha => majoranaPf_square_pos_mass hn hU ha) hh hm

theorem majoranaPf_nonneg (hn : Even n) (hU : U ∈ gaugeRegion n β)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ (majoranaPf U m).re := by
  have hh := isClosed_le (continuous_const (y := (0 : ℝ)))
    (Complex.continuous_re.comp (majoranaPf_mass_continuous U))
  rw [← closure_Ioc zero_ne_one] at hm
  exact closure_minimal (fun _ ha => (majoranaPf_pos_mass hn hU ha).le) hh hm

theorem majoranaPf_massless (hn : Even n) (hU : U ∈ gaugeRegion n β) :
    0 ≤ (majoranaPf U 0).re ∧ majoranaPf U 0 ^ 2 = (physicalOverlap U).det := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact ⟨majoranaPf_nonneg hn hU h0,
    (majoranaPf_square hn hU h0).trans (congrArg det (massiveOverlap_zero U))⟩

theorem majoranaPf_zero_iff (hn : Even n) (hU : U ∈ gaugeRegion n β) :
    (majoranaPf U 0).re = 0 ↔ (physicalOverlap U).det = 0 := by
  rw [← (majoranaPf_massless hn hU).2, ← majoranaPf_real]
  simp

theorem majoranaPf_free_pos (hn : Even n) : 0 < (majoranaPf (1 : BoxGauge n) 0).re := by
  have hU : (1 : BoxGauge n) ∈ gaugeRegion n 0 :=
    gaugeRegion_mem (gaugeDensity_one_pos _).ne'
  exact lt_of_le_of_ne (majoranaPf_massless hn hU).1
    (Ne.symm (mt (majoranaPf_zero_iff hn hU).mp (physicalOverlap_free_det n)))

end XuGap

#print axioms XuGap.majoranaPf_real
#print axioms XuGap.majoranaPf_continuous
#print axioms XuGap.continuous_slice_mass
#print axioms XuGap.continuous_slice_link
#print axioms XuGap.majoranaPf_mass_continuous
#print axioms XuGap.majoranaPf_link_continuous
#print axioms XuGap.majoranaPf_one
#print axioms XuGap.majoranaPf_square_pos_mass
#print axioms XuGap.majoranaPf_pos_mass
#print axioms XuGap.majoranaPf_square
#print axioms XuGap.majoranaPf_nonneg
#print axioms XuGap.majoranaPf_massless
#print axioms XuGap.majoranaPf_zero_iff
#print axioms XuGap.majoranaPf_free_pos
