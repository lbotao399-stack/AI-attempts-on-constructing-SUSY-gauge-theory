import SectorGap.Shift
import WardLib.StressCharge
import OddFaces

/-!
# Two radii for one charge

Normalize in time alone. The four-dimensional integral and the L¹
norm thus grow like the third power of the radius.
-/

noncomputable section

open MeasureTheory GoT GoT.Deriv GoT.WardLib.StressCharge Set LocalStress
open SectorGap.Local

namespace SectorGap.Windows

def fixed : Test := win 3 (by norm_num)

theorem profile : ChargeProfile 3 6 fixed := by
  simpa only [show (2 : ℝ)*3 = 6 by norm_num] using win_profile 3 (by norm_num)

def window (R : ℝ) : Test :=
  if p : 0 < R then ((R^3 : ℝ) : ℂ) • Point.scale R⁻¹ (inv_pos.mpr p).ne' fixed else 0

variable {R : ℝ}

theorem value (p : 0 < R) (x : E4) : window R x = (R⁻¹ : ℝ) * fixed (R⁻¹ • x) := by
  rw [window,dif_pos p,SchwartzMap.smul_apply,smul_eq_mul,Point.scale_apply,← mul_assoc,
    ← Complex.ofReal_mul,show R^3 * (R⁻¹)^4 = R⁻¹ by field_simp; ring]

theorem compact (p : 0 < R) : HasCompactSupport (window R) := by
  have k := profile.1.comp_smul (inv_pos.mpr p).ne'
  have e : (window R : E4 → ℂ) = fun x => (R⁻¹ : ℝ) * fixed (R⁻¹ • x) := funext (value p)
  rw [e]
  exact k.comp_left (g := fun z : ℂ => (R⁻¹ : ℝ) * z) (by simp)

theorem integral (p : 0 < R) :
    (∫ x, window R x) = ((R^3 : ℝ) : ℂ) * ∫ x, fixed x := by
  have e : (∫ x, Point.scale R⁻¹ (inv_pos.mpr p).ne' fixed x) = ∫ x, fixed x :=
    by simpa [PoincareRep.symbol] using Point.scale_symbol _ (inv_pos.mpr p) fixed 0
  simp only [window,dif_pos p,SchwartzMap.smul_apply,smul_eq_mul,integral_const_mul,e]

theorem norm (p : 0 < R) : l1 (window R) = R^3 * l1 fixed := by
  rw [window,dif_pos p]
  change (∫ x, ‖((R^3 : ℝ) : ℂ) * Point.scale R⁻¹ (inv_pos.mpr p).ne' fixed x‖) = _
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos p _),integral_const_mul]
  exact congrArg (R^3 * ·) (l1_scale fixed (inv_pos.mpr p))

theorem shift_time (p : 0 < R) {a : ℝ → ℝ} {x : E4} (s : ‖x‖ ≤ R)
    (k : tsupport a ⊆ Icc (-3) 3) :
    tsupport (fun t : ℝ => R⁻¹ * a (R⁻¹ * (t-x 0))) ⊆ Icc (-(4*R)) (4*R) := by
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  have h := k (subset_tsupport a (show a (R⁻¹ * (t-x 0)) ≠ 0 from
    fun h => ht (by simp [h])))
  have u : |x 0| ≤ R := (show |x 0| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x 0).trans s
  have lo := (le_inv_mul_iff₀ p).mp h.1
  have hi := (inv_mul_le_iff₀ p).mp h.2
  exact ⟨by linarith [(abs_le.mp u).1],by linarith [(abs_le.mp u).2]⟩

theorem time_one (p : 0 < R) {a : ℝ → ℝ} (x : E4) (e : ∫ t, a t = 1) :
    ∫ t : ℝ, R⁻¹ * a (R⁻¹ * (t-x 0)) = 1 := by
  have c := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ) a R⁻¹ (hR := (inv_pos.mpr p).le)
  rw [integral_const_mul,integral_sub_right_eq_self (fun t => a (R⁻¹*t)) (x 0)]
  simpa [smul_eq_mul,e,p.ne'] using congrArg (R⁻¹ * ·) c

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def vec (y : Fin 3 → ℝ) : E3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm y

theorem vec_norm (y) : ‖vec y‖^2 = ∑ k, y k ^ 2 := by
  simp [vec,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs]

theorem shift_space (p : 0 < R) {x : E4} (s : ‖x‖ ≤ R) {y : Fin 3 → ℝ}
    (b : ∑ k, y k ^ 2 ≤ (5*R)^2) :
    ∑ k, (R⁻¹ * (y k-x k.succ)) ^ 2 ≤ (6 : ℝ)^2 := by
  have hx : ‖x‖ ^ 2 = (x 0)^2 + ‖spatial x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
    simp [spatial,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs]
  have xs : ‖spatial x‖ ≤ R := le_trans
    (le_of_sq_le_sq (by nlinarith [sq_nonneg (x 0)]) (norm_nonneg x)) s
  have ys : ‖vec y‖ ≤ 5*R := le_of_sq_le_sq (by rwa [vec_norm]) (by positivity)
  have d : ‖R⁻¹ • (vec y - spatial x)‖ ≤ 6 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_le_iff₀ p]
    linarith [norm_sub_le (vec y) (spatial x)]
  rw [← vec_norm (fun k => R⁻¹ * (y k-x k.succ))]
  exact pow_le_pow_left₀ (norm_nonneg _) d 2

theorem translated (p : 0 < R) {x : E4} (s : ‖x‖ ≤ R) :
    ChargeProfile (4*R) (5*R) (tr x (window R)) := by
  obtain ⟨_,a,b,e,k,u,j⟩ := profile
  refine ⟨OddLocal.compact_tr _ (compact p) _,fun t => R⁻¹ * a (R⁻¹ * (t-x 0)),
    fun y => b (fun k => R⁻¹ * (y k-x k.succ)),fun z => ?_,shift_time p s k,
    time_one p x u,fun y hy => j _ (shift_space p s hy)⟩
  rw [SchwartzMap.compSubConstCLM_apply,value p,e]
  simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc]

theorem diamond {g : Test} (c : HasCompactSupport g) : ∃ ρ, InDiamond ρ g := by
  have d : Continuous (fun x : E4 => |x 0| + ‖spatial x‖) :=
    (OddLocal.coord 0).abs.add OddLocal.continuous_spatial.norm
  obtain ⟨r,p⟩ := (c.isCompact.image d).bddAbove
  refine ⟨r+1,fun x hx => ?_⟩
  rw [← spatial_norm]
  exact (p (mem_image_of_mem _ hx)).trans_lt (lt_add_one _)

end SectorGap.Windows

#print axioms SectorGap.Windows.translated
