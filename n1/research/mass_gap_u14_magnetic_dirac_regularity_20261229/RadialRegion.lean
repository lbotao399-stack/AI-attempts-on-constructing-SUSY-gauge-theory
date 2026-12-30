import Regularity.RadialWeight

/-!
# Uniform coercivity of the weight away from the initial zero ball
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset


def region (a : Vec) (R : ℝ) := {x | radSq a x < R^2}

theorem region_open (a : Vec) (R : ℝ) : IsOpen (region a R) :=
  isOpen_lt (radial_smooth a).continuous continuous_const

theorem region_ball {a x : Vec} {R : ℝ} (p : 0 < R) (q : x ∈ region a R) : dist x a < R :=
  lt_of_pow_lt_pow_left₀ 2 p.le ((rad_below a x).trans_lt q)

theorem region_large (a y : Vec) : ∃ R : ℝ, 0 < R ∧ y ∈ region a R := by
  obtain ⟨R,r⟩ := exists_gt (Real.sqrt (radSq a y))
  have b := (Real.sqrt_nonneg _).trans_lt r
  exact ⟨R,b,(Real.sqrt_lt (rad_nonneg _ _) b.le).mp r⟩

theorem gain_uniform {a : Vec} {r : ℝ} (hr : 0 < r) (v : Trial)
    (p : ∀ x, dist x a < r → v.val x = 0) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x, v.val x ≠ 0 → δ ≤ gainFn a c x := by
  let c := min 1 ((r^2)^2/4)
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  have h1 : c ≤ 1 := min_le_left _ _
  have h2 : c ≤ (r^2)^2/4 := min_le_right _ _
  have h0 : c^2+c < (r^2)^2 := by nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
  have b := v.support.isCompact.inter_right (show IsClosed {x | r^2 ≤ radSq a x} from
    isClosed_le continuous_const (radial_smooth a).continuous)
  obtain ⟨δ,d,h⟩ := b.exists_forall_le' (gain_smooth a hc).continuous.continuousOn
    (a:=0) (fun x hx => gain_positive a hc (h0.trans_le (pow_le_pow_left₀ (sq_nonneg _) hx.2 2)))
  refine ⟨_,δ,hc,d,fun x hx => h x ⟨subset_tsupport _ hx,?_⟩⟩
  have t : r ≤ dist x a := le_of_not_gt fun g => hx (p x g)
  exact (pow_le_pow_left₀ hr.le t 2).trans (rad_below a x)

theorem weight_in {a x : Vec} {c t R : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (p : x ∈ region a R) : 1 ≤ weight a c ((R^2+c)⁻¹) t x :=
  Real.one_le_exp_iff.mpr (mul_nonneg ht (sub_nonneg.mpr (Real.log_le_log
    (by positivity) (add_le_add_left (inv_anti₀ (rad_plus a hc x)
      (add_le_add_right (show radSq a x < R^2 from p).le _)) _))))

theorem weight_out {a x : Vec} {c t R : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (p : x ∉ region a R) : weight a c ((R^2+c)⁻¹) t x ≤ 1 := by
  have h : R^2 ≤ radSq a x := le_of_not_gt p
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht
    (sub_nonpos.mpr (Real.log_le_log (log_arg a hc x) (add_le_add_left
      (inv_anti₀ (by positivity) (add_le_add_right h _)) _))))

#print axioms XuGap.MagneticGrid.Regularity.region
#print axioms XuGap.MagneticGrid.Regularity.region_open
#print axioms XuGap.MagneticGrid.Regularity.region_ball
#print axioms XuGap.MagneticGrid.Regularity.region_large
#print axioms XuGap.MagneticGrid.Regularity.gain_uniform
#print axioms XuGap.MagneticGrid.Regularity.weight_in
#print axioms XuGap.MagneticGrid.Regularity.weight_out

end XuGap.MagneticGrid.Regularity
