import ChargeLimit.MovingForms
import ChargeLimit.SchwartzShift
import ChargeLimit.Glue

/-! Holomorphic translation of a compact product along the imaginary
time ray used in the target. Real displacements translate the individual
tests. Convergence with those moving tests is a theorem. -/
noncomputable section
open Paper Complex Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Ordered
open Physical

variable {k : ℕ} {D : Data}

def rayStep (k : ℕ) : Points k := fun j =>
  WithLp.toLp 2 fun μ => if μ = 3 then (k:ℝ) - (j.val:ℝ) else 0

def ray (z : ℂ) (x : Points k) := shifted z.im (x - z.re • rayStep k)

lemma ray_eq (z : ℂ) (x : Points k) (j : Fin k) (μ : Fin 4) :
    ray z x j μ = x j μ - if μ = 3 then z * ((k:ℂ) - j.val) else 0 := by
  by_cases h : μ = 3
  · simp only [ray,shifted,Pi.sub_apply,Pi.smul_apply,PiLp.sub_apply,PiLp.smul_apply,
      smul_eq_mul,rayStep,if_pos h,ofReal_sub,ofReal_mul,ofReal_natCast]
    conv_rhs => rw [← re_add_im z]
    ring
  · simp [ray,shifted,h,rayStep]

lemma ray_continuous : Continuous (fun p : ℂ × Points k => ray p.1 p.2) := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  simp_rw [ray_eq]
  split <;> fun_prop

lemma ray_diff (x : Points k) : Differentiable ℂ (fun z => ray z x) := by
  refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
  simp_rw [ray_eq]
  split <;> fun_prop

def follow (h : Fin k → Test) (z : ℂ) (j : Fin k) : Test :=
  shiftBy (-(z.re • rayStep k j)) (h j)

lemma follow_continuous (h : Fin k → Test) (j : Fin k) : Continuous (fun z => follow h z j) :=
  (shift_continuous _).comp ((continuous_re.smul continuous_const).neg)

def Data.along (D : Data) (a : Fin k → Paper.Field) (h : Fin k → Test) (z : ℂ) :=
  ∫ x : Points k, packet h x * D.extension a (ray z x)

lemma along_eq (D : Data) (a : Fin k → Paper.Field) (h : Fin k → Test) (z : ℂ) :
    D.along a h z = D.smeared a (follow h z) z.im := by
  unfold Data.smeared
  rw [← integral_sub_right_eq_self _ (z.re • rayStep k)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  simp only [follow,packet,shiftBy_apply,Pi.sub_apply,Pi.smul_apply,sub_neg_eq_add,sub_add_cancel,ray]

variable (r : Regular D)
include r

lemma Regular.along_diff (a : Fin k → Paper.Field) (h : Fin k → Test)
    (hc : ∀ j, HasCompactSupport (⇑(h j))) : DifferentiableOn ℂ (D.along a h) Glue.upper := by
  let G (z : ℂ) (x : Points k) := packet h x * D.extension a (ray z x)
  have he : D.along a h = fun z => ∫ x in tsupport (packet h), G z x := by
    funext z
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun x hx => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _
  rw [he]
  apply compact_integral Glue.open_upper (packet_compact hc)
  · exact ((packet_smooth h).continuous.comp continuous_snd).continuousOn.mul
      ((r.provides a).1.continuousOn.comp ray_continuous.continuousOn
        (fun _ hp => shifted_inside hp.1 _))
  · intro x _
    exact ((r.provides a).1.comp (ray_diff x).differentiableOn
      (fun _ hz => shifted_inside hz _)).const_mul _

lemma Regular.along_tendsto (a : Fin k → Paper.Field) (h : Fin k → Test)
    (z : ℂ) (hz : z.im = 0) :
    Tendsto (D.along a h) (𝓝[Glue.upper] z) (𝓝 (values D a (follow h z))) := by
  have he : Tendsto Complex.im (𝓝[Glue.upper] z) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,self_mem_nhdsWithin⟩
    rw [← hz]
    exact (continuous_im.tendsto z).mono_left nhdsWithin_le_nhds
  have ht := r.moving a he (follow h) (follow h z)
    (fun i => ((follow_continuous h i).tendsto z).mono_left nhdsWithin_le_nhds)
  exact ht.congr (fun w => (along_eq D a h w).symm)

end ChargeLimit.Ordered
