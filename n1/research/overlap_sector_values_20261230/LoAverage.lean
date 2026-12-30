import LoWindow
import LoDifferential

/-!
# Uniform approximation by small averages on a smaller disc
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzFirst
variable {T : Theory} {G : ℝ → T.H} {δ x b : ℝ}

theorem window_bound (c : Continuous G) (p : 0 < b) {m : ℝ}
    (e : ∀ t ∈ uIoc x (x+b), ‖G t - G x‖ ≤ m) :
    ‖b⁻¹ • segment T G b x - G x‖ ≤ m := by
  have a := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => G t - G x) e
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,
    add_sub_cancel_left,abs_of_pos p] at a
  have g : b⁻¹ • segment T G b x - G x = b⁻¹ • (segment T G b x - b • G x) := by
    rw [smul_sub,inv_smul_smul₀ p.ne']
  rw [g,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p,mul_comm b m]
  exact a

def average (T : Theory) (G : ℝ → T.H) (b : ℝ) (z : ℂ) : T.H :=
  ((b⁻¹:ℝ):ℂ) • continuation T (segment T G b) z

theorem average_error (T : Theory) (G : ℝ → T.H) (b : ℝ) (z : ℂ) :
    dist (continuation T G z) (average T G b z) =
      ‖b⁻¹ • segment T G b z.re - G z.re‖ := by
  rw [average,continuation,continuation,← map_smul,Complex.coe_smul,
    dist_comm,dist_eq_norm,← map_sub,LinearIsometryEquiv.norm_map]

theorem uniform (p : 0 < δ) (c : Continuous G) :
    TendstoUniformlyOn (average T G) (continuation T G) (𝓝[>] 0) (Metric.ball 0 (δ/2)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε k
  have u := (isCompact_Icc (a := -δ) (b := δ)).uniformContinuousOn_of_continuous c.continuousOn
  obtain ⟨r,rp,w⟩ := Metric.uniformContinuousOn_iff.mp u (ε/2) (half_pos k)
  filter_upwards [Ioo_mem_nhdsGT (half_pos p),Ioo_mem_nhdsGT rp] with b hb hr
  intro z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  have d := (Complex.abs_re_le_norm z).trans_lt hz
  rw [average_error]
  refine lt_of_le_of_lt (window_bound c hb.1 (m := ε/2) ?_) (by linarith)
  intro t ht
  rw [Set.uIoc_of_le (by linarith [hb.1])] at ht
  have y : t ∈ Icc (-δ) δ := by rw [abs_lt] at d; constructor <;> linarith [ht.1,ht.2,hb.2]
  have a : z.re ∈ Icc (-δ) δ := by rw [abs_lt] at d; constructor <;> linarith
  have f : dist t z.re < r := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,hr.2]
  exact (dist_eq_norm (G t) (G z.re) ▸ (w _ y _ a f)).le

#print axioms LorentzFirst.window_bound
#print axioms LorentzFirst.average
#print axioms LorentzFirst.average_error
#print axioms LorentzFirst.uniform
end LorentzFirst
