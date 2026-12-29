import XuGap.Sprint03Haar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp

/-! Two normal rotations of one plaquette q=(w,u,v,z) in the unit sphere.
The same scalar coordinate w is used twice. The rotations need not commute. -/
noncomputable section
open MeasureTheory
namespace XuGap.Sprint03
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Motion μ} {G D E K u v w : Ω → ℝ}

def cut (s x : ℝ) := s * Real.arctan (x / s)
def bump (s x : ℝ) := 1 / (1 + (x / s) ^ 2)

theorem cut_bound {s : ℝ} (hs : 0 < s) (x : ℝ) : |cut s x| ≤ s * (Real.pi / 2) := by
  rw [cut, abs_mul, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩) hs.le

theorem bump_floor {s x : ℝ} (hs : 0 < s) (hx : |x| ≤ s) : 1 / 2 ≤ bump s x := by
  have h : |x / s| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]
    exact hx
  unfold bump
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_le_sq.mpr (show |x / s| ≤ |(1 : ℝ)| by rwa [abs_one])]

theorem cut_deriv {s : ℝ} (hs : 0 < s) (x : ℝ) : HasDerivAt (cut s) (bump s x) x := by
  have h := ((Real.hasDerivAt_arctan (x / s)).comp x ((hasDerivAt_id' x).div_const s)).const_mul s
  convert h using 1
  unfold bump
  field_simp
  ring

theorem bump_cont (s : ℝ) : Continuous (bump s) :=
  continuous_const.div (continuous_const.add ((continuous_id.div_const _).pow _))
    (fun _ => by dsimp; positivity)

theorem cut_along {s : ℝ} (hs : 0 < s) (a : Along X u w) :
    Along X (fun x => cut s (u x)) (fun x => bump s (u x) * w x) := by
  refine ⟨(continuous_iff_continuousAt.mpr (fun z => (cut_deriv hs z).continuousAt)).comp a.val,
    ((bump_cont s).comp a.val).mul a.vel, ?_⟩
  exact fun x t => (cut_deriv hs _).comp t (a.diff x t)

def flux (w u G D : ℝ) := w ^ 2 * D - 3 * u * w * G
def mixed (w u v G D E K : ℝ) := w ^ 2 * K - 2 * v * w * D + 3 * u * v * G - 3 * u * w * E

/-- First divergence. The v cutoff is invariant under the u rotation. -/
theorem first_flux (a : Along X G D) (c : Along X w (fun x => -u x))
    (hv : Continuous v) (fixv : ∀ t x, v (X.act t x) = v x) (s : ℝ) :
    Along X (fun x => w x ^ 3 * G x * bump s (v x))
      (fun x => w x * flux (w x) (u x) (G x) (D x) * bump s (v x)) := by
  have hu : Continuous u := by simpa using c.vel.neg
  have hc := (bump_cont s).comp hv
  refine ⟨((c.val.pow 3).mul a.val).mul hc,
    (c.val.mul (((c.val.pow 2).mul a.vel).sub
      (((continuous_const.mul hu).mul c.val).mul a.val))).mul hc, ?_⟩
  intro x t
  simp_rw [fixv]
  convert (((c.diff x t).pow 3).mul (a.diff x t)).mul_const (bump s (v x)) using 1
  unfold flux
  ring

/-- Second divergence, in its prescribed order K=YXG. -/
theorem second_flux (a : Along Y G E) (b : Along Y D K)
    (c : Along Y w (fun x => -v x)) (hu : Continuous u)
    (fixu : ∀ t x, u (Y.act t x) = u x) {s : ℝ} (hs : 0 < s) :
    Along Y (fun x => flux (w x) (u x) (G x) (D x) * cut s (u x))
      (fun x => mixed (w x) (u x) (v x) (G x) (D x) (E x) (K x) * cut s (u x)) := by
  have hv : Continuous v := by simpa using c.vel.neg
  have hc := (continuous_iff_continuousAt.mpr (fun z => (cut_deriv hs z).continuousAt)).comp hu
  refine ⟨(((c.val.pow 2).mul b.val).sub
      (((continuous_const.mul hu).mul c.val).mul a.val)).mul hc,
    (((((c.val.pow 2).mul b.vel).sub (((continuous_const.mul hv).mul c.val).mul b.val)).add
      (((continuous_const.mul hu).mul hv).mul a.val)).sub
      (((continuous_const.mul hu).mul c.val).mul a.vel)).mul hc, ?_⟩
  intro x t
  simp_rw [fixu]
  unfold flux mixed
  convert ((((c.diff x t).pow 2).mul (b.diff x t)).sub
    (((c.diff x t).const_mul (3 * u x)).mul (a.diff x t))).mul_const (cut s (u x)) using 1
  ring

variable [BorelSpace Ω] [CompactSpace Ω] [IsFiniteMeasure μ]

theorem normal_identity
    (a : Along X G D) (b : Along Y G E) (k : Along Y D K)
    (xu : Along X u w) (xw : Along X w (fun x => -u x))
    (yv : Along Y v w) (yw : Along Y w (fun x => -v x))
    (fixv : ∀ t x, v (X.act t x) = v x) (fixu : ∀ t x, u (Y.act t x) = u x)
    {s : ℝ} (hs : 0 < s) :
    (∫ x, G x * w x ^ 4 * bump s (u x) * bump s (v x) ∂μ) =
      ∫ x, mixed (w x) (u x) (v x) (G x) (D x) (E x) (K x) *
        cut s (u x) * cut s (v x) ∂μ := by
  have p := (first_flux a xw yv.val fixv s).ibp (cut_along hs xu)
  have q := (second_flux b k yw xu.val fixu hs).ibp (cut_along hs yv)
  refine Eq.trans ?_ (p.trans (Eq.trans ?_ ((congrArg Neg.neg q).trans (neg_neg _))))
  · apply integral_congr_ae
    filter_upwards with x
    ring
  · apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards with x
    ring

end XuGap.Sprint03
#print axioms XuGap.Sprint03.cut
#print axioms XuGap.Sprint03.bump
#print axioms XuGap.Sprint03.cut_bound
#print axioms XuGap.Sprint03.bump_floor
#print axioms XuGap.Sprint03.cut_deriv
#print axioms XuGap.Sprint03.bump_cont
#print axioms XuGap.Sprint03.cut_along
#print axioms XuGap.Sprint03.flux
#print axioms XuGap.Sprint03.mixed
#print axioms XuGap.Sprint03.first_flux
#print axioms XuGap.Sprint03.second_flux
#print axioms XuGap.Sprint03.normal_identity
