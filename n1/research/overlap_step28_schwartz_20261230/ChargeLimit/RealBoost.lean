import ChargeLimit.AngularTests

/-! From fixed-order Euclidean rotations near the identity to
arbitrary real rapidity on the whole tube. -/
noncomputable section
open Paper Complex Filter
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Physical Physical.Frames Wedge
variable {k : ℕ} {z : ComplexPoints k} {D : Data}

lemma boost_tube (t : ℝ) (hz : z ∈ tube k) : Wedge.move t z ∈ tube k := by
  intro i j hij
  let x : X := WithLp.toLp 2 fun μ => (z i μ - z j μ).im
  have he (μ : Fin 4) : (Wedge.move t z i μ - Wedge.move t z j μ).im = L (boost t) x μ := by
    rw [boost_action]
    fin_cases μ <;> simp [x,Wedge.move,Wedge.motion,realAction,← ofReal_sinh] <;> ring
  have ht : x 3 < 0 := (hz i j hij).1
  have hq : 0 < lorentzForm x x := (hz i j hij).2
  simp only [he]
  refine ⟨?_,by rw [quadratic]; exact hq⟩
  have hs : x 2 ^ 2 < (-x 3)^2 := by
    simp [lorentzForm,metric,Fin.sum_univ_four] at hq
    nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  have hx : |x 2| < -x 3 :=
    (sq_lt_sq₀ (abs_nonneg _) (neg_nonneg.mpr ht.le)).mp (by simpa using hs)
  obtain ⟨hl,hr⟩ := abs_lt.mp hx
  rw [boost_action]
  change Real.cosh t * x 3 - Real.sinh t * x 2 < 0
  rw [Real.cosh_eq,Real.sinh_eq]
  linarith [mul_neg_of_pos_of_neg (Real.exp_pos t) (show x 3 - x 2 < 0 by linarith),
    mul_neg_of_pos_of_neg (Real.exp_pos (-t)) (show x 3 + x 2 < 0 by linarith)]

lemma angle_tendsto : Tendsto angle (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : Continuous angle := by unfold angle; fun_prop
    simpa [angle] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  exact mul_ne_zero (ofReal_ne_zero.mpr (show 0 < θ from hθ).ne') I_ne_zero

theorem Angular.boost (ha : Angular D) (hd : Ordered.Regular D) (l : Fin k → Paper.Field)
    (hz : z ∈ tube k) (t : ℝ) :
    D.extension l z = expanded D l t z := by
  let U := (fun s => Wedge.move s z) ⁻¹' tube k
  have ho : IsOpen U := (tube_open k).preimage (Wedge.move_analytic z).continuous
  have h0 : (0:ℂ) ∈ U := by simpa [U] using hz
  have hs : segment ℝ (0:ℂ) t ⊆ U := by
    rintro _ ⟨a,b,_,_,_,rfl⟩
    simpa only [smul_zero,zero_add,Complex.real_smul,ofReal_mul,U,Set.mem_preimage] using
      boost_tube (b*t) hz
  have hd' : DifferentiableOn ℂ (fun s => expanded D l s z) U := by
    apply DifferentiableOn.fun_sum
    intro m _
    exact (Wedge.weight_analytic l m).differentiableOn.mul
      ((hd.provides m).1.comp (Wedge.move_analytic z).differentiableOn (fun _ hm => hm))
  have he : ∃ᶠ s in 𝓝[≠] (0:ℂ), (fun _ => D.extension l z) s = expanded D l s z := by
    apply angle_tendsto.frequently
    apply Eventually.frequently
    filter_upwards [(ha.fixed l).filter_mono nhdsWithin_le_nhds,
      angle_tendsto.eventually (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds h0))] with θ hθ ht
    exact hθ.extend hd hz ht
  exact analyticOnNhd_const.eqOn_of_preconnected_of_frequently_eq
    ((hd'.analyticOnNhd ho).mono hs) (convex_segment _ _).isPreconnected
    (left_mem_segment ℝ 0 (t:ℂ)) he (right_mem_segment ℝ 0 (t:ℂ))

end ChargeLimit.Rotation
