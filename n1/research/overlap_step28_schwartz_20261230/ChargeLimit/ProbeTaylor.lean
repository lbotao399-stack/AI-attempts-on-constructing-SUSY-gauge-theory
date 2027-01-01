import ChargeLimit.ProbeJet

/-! Cubic remainder on segments, in the ambient sup norm and without a dimension factor. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ}


open Chart (diag line)

lemma scalar {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ z ∈ Ioo (0:ℝ) 1, f 1 - f 0 - _root_.deriv f 0 - iteratedDeriv 2 f 0 / 2 =
      iteratedDeriv 3 f z / 6 := by
  have hs : ContDiff ℝ ((2:ℕ) + 1 : ℕ∞ω) f := by
    simpa only [Nat.cast_add,Nat.cast_one] using contDiff_infty.mp hf (2+1)
  obtain ⟨z,hz,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2)
    zero_ne_one hs.contDiffOn
  rw [uIoo_of_lt zero_lt_one] at hz
  refine ⟨z,hz,?_⟩
  have hu : ∀ n : ℕ, iteratedDerivWithin n f (uIcc 0 1) 0 = iteratedDeriv n f 0 :=
    fun n => iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      (contDiff_infty.mp hf n).contDiffAt left_mem_uIcc
  rw [taylor_within_apply] at he
  simp only [hu] at he
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith

lemma pull {n : ℕ} {f : F → G} (hf : ContDiff ℝ ∞ f) (T : E →L[ℝ] F) (x : E) :
    ‖iteratedFDeriv ℝ n (f ∘ T) x‖ ≤ ‖iteratedFDeriv ℝ n f (T x)‖ * ‖T‖ ^ n := by
  rw [T.iteratedFDeriv_comp_right (contDiff_infty.mp hf n) x le_rfl]
  simpa using (iteratedFDeriv ℝ n f (T x)).norm_compContinuousLinearMap_le (fun _ => T)

lemma Jet.taylor (h : ∀ z, ‖z‖ ≤ ‖x‖ → Jet f z A K) :
    |f x - f 0 - fderiv ℝ f 0 x - diag f 0 x / 2| ≤ A*K^3*‖x‖^3 := by
  have h0 := h 0 (by simp)
  have h2 : ContDiffAt ℝ 2 f 0 := (contDiff_infty.mp h0.smooth 2).contDiffAt
  have hd := Chart.first (x:=0) (u:=x) (t:=0) (f:=f) (by rwa [Chart.start])
  rw [Chart.start] at hd
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have he : f ∘ T = (fun s => f (line 0 x s)) := by
    ext; simp [line,T]
  obtain ⟨z,hz,hu⟩ := scalar (h0.smooth.comp T.contDiff)
  have hz' : ‖T z‖ ≤ ‖x‖ := by
    change ‖z • x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hz.2.le
  have ht : ‖T‖ ≤ ‖x‖ := by
    apply T.opNorm_le_bound (norm_nonneg _)
    intro s
    change ‖s • x‖ ≤ _
    rw [norm_smul,mul_comm]
  have hb := (pull (n:=3) h0.smooth T z).trans
    (mul_le_mul ((h (T z) hz').norm 3 le_rfl) (pow_le_pow_left₀ (norm_nonneg _) ht 3)
      (by positivity) (by have := h0.a; have := h0.k; positivity))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hb
  have hc : (f ∘ T) 1 = f x := by simp [T]
  rw [hc,show (f ∘ T) 0 = f 0 by simp] at hu
  have he' := congrArg (fun g => _root_.deriv g 0) he
  have he'' := congrArg (fun g => iteratedDeriv 2 g 0) he
  rw [he',hd.deriv,he'',Chart.along h2] at hu
  rw [hu, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans hb

end ChargeLimit.Laplace.Probe
