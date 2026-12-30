import FittedCoupling.Series

/-!
# Testing a local label on a curved input

Only affine complex lines and local boundedness in the analytic variables
are used. The physical link configuration and its hard tests stay fixed.
-/

noncomputable section

open Set Metric Filter Topology Asymptotics

namespace FittedCoupling

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {g : A → E}

/-- A label on each complex line inside the indicated domain. -/
def LineTest (g : A → E) (D : Set A) : Prop :=
  ∀ x y : A, DifferentiableOn ℂ (fun w : ℂ => g (x + w • y))
    {w : ℂ | x + w • y ∈ D}

/-- Schwarz on the line through two nearby inputs. No dimension enters. -/
theorem radial_cost {D : Set A} (h : LineTest g D)
    {M : ℝ} (hb : ∀ x ∈ D, ‖g x‖ ≤ M) {x y : A} {r : ℝ}
    (hy : ball y r ⊆ D) (hx : dist x y < r) :
    dist (g x) (g y) ≤ (M+M+1)/r * dist x y := by
  by_cases he : x = y
  · simp [he]
  rw [dist_eq_norm] at hx
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hr := hp.trans hx
  let f (w : ℂ) := y + w • (x-y)
  have hm : MapsTo f (ball (0 : ℂ) (r/‖x-y‖)) D := by
    intro w hw
    apply hy
    rw [mem_ball, dist_eq_norm]
    simp only [f, add_sub_cancel_left, norm_smul]
    exact (lt_div_iff₀ hp).mp (mem_ball_zero_iff.mp hw)
  have h1 : (1 : ℂ) ∈ ball 0 (r/‖x-y‖) := by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ hp, one_mul]
    exact hx
  have heq := disk_modulus (div_pos hr hp) ((h y (x-y)).mono hm)
    (fun w hw => hb (f w) (hm hw)) h1
  simpa only [one_smul, add_sub_cancel, zero_smul, add_zero, dist_zero_right,
    sub_zero, norm_one, mul_one, div_div_eq_mul_div, dist_eq_norm, div_mul_eq_mul_div] using heq

/-- Transfer the derivative from the affine tangent to the actual path.
The radial estimate compares two moving inputs with a common constant. -/
theorem along_curve {v : ℂ → A} {z : ℂ} {D : Set A} (hv : DifferentiableAt ℂ v z)
    (ho : D ∈ 𝓝 (v z)) (h : LineTest g D) {M : ℝ} (hb : ∀ x ∈ D, ‖g x‖ ≤ M) :
    DifferentiableAt ℂ (fun u => g (v u)) z := by
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp ho
  let tangent (u : ℂ) := v z + (u-z) • deriv v z
  have eq : tangent z = v z := by simp [tangent]
  have hc : ContinuousAt tangent z := by unfold tangent; fun_prop
  have hd : DifferentiableAt ℂ (fun u => g (tangent u)) z := by
    have q : Continuous (fun w : ℂ => v z + w • deriv v z) := by fun_prop
    have localLine : {w : ℂ | v z + w • deriv v z ∈ D} ∈ 𝓝 (z-z) := by
      apply q.continuousAt.preimage_mem_nhds
      simpa using ho
    have hd' : DifferentiableAt ℂ (fun u : ℂ => u - z) z := by fun_prop
    have step := (h (v z) (deriv v z)).differentiableAt localLine
    exact step.comp (f := fun u => u - z) z hd'
  have hbig : (fun u => g (v u) - g (tangent u)) =O[𝓝 z]
      (fun u => v u - v z - (u-z) • deriv v z) := by
    apply isBigO_iff.mpr
    refine ⟨(M+M+1)/(R/2), ?_⟩
    have hn := ball_mem_nhds (v z) (show 0 < R/4 by positivity)
    have ht : ball (v z) (R/4) ∈ 𝓝 (tangent z) := eq.symm ▸ hn
    filter_upwards [hv.continuousAt.preimage_mem_nhds hn, hc.preimage_mem_nhds ht]
      with u hu htu
    have h1 : dist (v u) (v z) < R/4 := hu
    have h2 : dist (tangent u) (v z) < R/4 := htu
    have near : dist (v u) (tangent u) < R/2 := by
      linarith [dist_triangle_right (v u) (tangent u) (v z)]
    have room : ball (tangent u) (R/2) ⊆ D :=
      (ball_subset_ball' (by linarith : R/2 + dist (tangent u) (v z) ≤ R)).trans hsub
    simpa only [dist_eq_norm, tangent, sub_add_eq_sub_sub] using radial_cost h hb room near
  have hsmall := hbig.trans_isLittleO (hasDerivAt_iff_isLittleO.mp hv.hasDerivAt)
  apply HasDerivAt.differentiableAt (f' := deriv (fun u => g (tangent u)) z)
  rw [hasDerivAt_iff_isLittleO]
  apply (hsmall.add (hasDerivAt_iff_isLittleO.mp hd.hasDerivAt)).congr _ (fun _ => rfl)
  intro u
  dsimp only
  rw [eq]
  abel

/-- A sufficient condition for the single-label test of the list
constructor. The bounding neighborhood and constant may depend on both
the label and the point. -/
theorem test_of_lines {D : Set A}
    (h : ∀ x ∈ D, ∃ B ∈ 𝓝 x, LineTest g B ∧ ∃ M, ∀ y ∈ B, ‖g y‖ ≤ M)
    {U : Set ℂ} (ho : IsOpen U) {v : ℂ → A}
    (hv : DifferentiableOn ℂ v U) (hm : MapsTo v U D) :
    DifferentiableOn ℂ (fun z => g (v z)) U := by
  intro z hz
  obtain ⟨_, hr, hl, _, hb⟩ := h _ (hm hz)
  exact (along_curve (hv.differentiableAt (ho.mem_nhds hz)) hr hl hb).differentiableWithinAt

end FittedCoupling

#print axioms FittedCoupling.radial_cost
#print axioms FittedCoupling.along_curve
#print axioms FittedCoupling.test_of_lines
