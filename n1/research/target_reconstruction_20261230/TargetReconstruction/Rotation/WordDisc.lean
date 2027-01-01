import TargetReconstruction.Rotation.Rate

/-! # Gluing two analytic charts and estimating the linear remainder -/

namespace TargetReconstruction.Rotation.Word
open Complex MeasureTheory Filter Topology Metric Paper
noncomputable section

def window (d : ℝ) := ball (0 : ℂ) (8*d) ∩ {z | z.re < 3/4}

lemma mem_window {z : ℂ} {d : ℝ} : z ∈ window d ↔ ‖z‖ < 8*d ∧ z.re < 3/4 := by
  simp [window]

lemma window_open (d : ℝ) : IsOpen (window d) :=
  isOpen_ball.inter (isOpen_lt continuous_re continuous_const)

private lemma window_convex (d : ℝ) : Convex ℝ (window d) :=
  (convex_ball _ _).inter (convex_halfSpace_lt reLm.isLinear (3/4))

private lemma cauchy {d a B : ℝ} (hd : 0 < d) {f : ℂ → ℂ}
    (h : DifferentiableOn ℂ f (ball 0 (a+2*d)))
    (b : ∀ z ∈ ball (0 : ℂ) (a+2*d), ‖f z‖ ≤ B) :
    ∀ z ∈ ball (0 : ℂ) a, ‖deriv f z‖ ≤ B/d := by
  intro z hz
  have sub : closedBall z d ⊆ ball (0:ℂ) (a+2*d) := by
    intro w hw
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hw
    linarith [dist_triangle w z 0]
  exact norm_deriv_le_of_forall_mem_sphere_norm_le hd (h.diffContOnCl_ball sub)
    fun w hw => b _ (sub (sphere_subset_closedBall hw))

lemma linear_error {d B : ℝ} (hd : 1 ≤ d) {f : ℂ → ℂ}
    (h : DifferentiableOn ℂ f (ball 0 (6*d)))
    (b : ∀ z ∈ ball (0 : ℂ) (6*d), ‖f z‖ ≤ B) :
    ‖f 1 - f 0 - deriv f 0‖ ≤ B/d/d := by
  have dp : 0 < d := by linarith
  have b' : ∀ z ∈ ball (0:ℂ) (4*d), ‖deriv f z‖ ≤ B/d :=
    cauchy dp (by convert h using 2; ring_nf) (by convert b using 2; ring_nf)
  have h' : DifferentiableOn ℂ (deriv f) (ball 0 (6*d)) := h.deriv isOpen_ball
  have b'' : ∀ z ∈ ball (0:ℂ) (2*d), ‖deriv (deriv f) z‖ ≤ B/d/d :=
    cauchy dp (h'.mono (ball_subset_ball (by linarith))) (by convert b' using 2; ring_nf)
  have h0 : (0:ℂ) ∈ ball (0:ℂ) (2*d) := mem_ball_self (by positivity)
  have h1 : (1:ℂ) ∈ ball (0:ℂ) (2*d) := by simp; linarith
  have sub : ball (0:ℂ) (2*d) ⊆ ball 0 (6*d) := ball_subset_ball (by linarith)
  let g := fun z : ℂ => f z - z * deriv f 0
  have dg (z) (hz : z ∈ ball (0:ℂ) (2*d)) : HasDerivAt g (deriv f z - deriv f 0) z := by
    simpa [g] using! (h.differentiableAt (isOpen_ball.mem_nhds (sub hz))).hasDerivAt.sub
      ((hasDerivAt_id' z).mul_const (deriv f 0))
  have bg : ∀ z ∈ closedBall (0:ℂ) 1, ‖deriv g z‖ ≤ B/d/d := by
    intro z hz
    have hz' : z ∈ ball (0:ℂ) (2*d) := closedBall_subset_ball (by linarith) hz
    rw [(dg _ hz').deriv]
    apply ((convex_ball _ _).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => h'.differentiableAt (isOpen_ball.mem_nhds (sub hx))) b'' h0 hz').trans
    exact mul_le_of_le_one_right (by simpa using (norm_nonneg _).trans (b'' 0 h0))
      (by simpa [mem_closedBall] using hz)
  have e := (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (dg x (closedBall_subset_ball (by linarith) hx)).differentiableAt)
    bg (by simp : (0:ℂ) ∈ closedBall (0:ℂ) 1) (by simp : (1:ℂ) ∈ closedBall (0:ℂ) 1)
  simpa [g, sub_right_comm (f 1)] using e

lemma glue {d B : ℝ} (hd : 1 ≤ d) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (window d)) (hg : DifferentiableOn ℂ g (window d))
    (bf : ∀ z ∈ window d, ‖f z‖ ≤ B) (bg : ∀ z ∈ window d, ‖g z‖ ≤ B)
    (he : ∀ x : ℝ, (x:ℂ) ∈ window d → 1-(x:ℂ) ∈ window d → f x = g (1-x)) :
    ‖g 0 - f 0 - deriv f 0‖ ≤ B/d/d := by
  let U := window d
  let V := (fun z : ℂ => 1-z) ⁻¹' U
  have ou := window_open d
  have ov : IsOpen V := ou.preimage (by fun_prop)
  have cv : Convex ℝ V := by
    intro x hx y hy a b ha hb hab
    change 1 - (a • x + b • y) ∈ window d
    rw [show 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) by
      simp only [smul_sub]; rw [sub_add_sub_comm, ← add_smul, hab, one_smul]]
    exact window_convex d hx hy ha hb hab
  let G := fun z : ℂ => g (1-z)
  have dg : DifferentiableOn ℂ G V := hg.comp
    (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => 1-z) V) fun _ h => h
  have agree : Set.EqOn f G (U ∩ V) := by
    have ht : Tendsto ofReal (𝓝[≠] (1/2:ℝ)) (𝓝[≠] ((↑(1/2:ℝ)):ℂ)) :=
      continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (fun x hx => fun e => hx (ofReal_injective e))
    have hc : ((↑(1/2:ℝ)):ℂ) ∈ U ∩ V := by
      have e : (↑(1/2:ℝ):ℂ) ∈ U := by
        rw [show U = window d from rfl, mem_window, norm_real, ofReal_re, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0:ℝ)<1/2)]
        constructor <;> linarith
      exact ⟨e, show 1 - (↑(1/2:ℝ):ℂ) ∈ U by
        rw [show 1 - (↑(1/2:ℝ):ℂ) = (↑(1/2:ℝ):ℂ) by push_cast; ring]; exact e⟩
    apply ((hf.analyticOnNhd ou).mono Set.inter_subset_left).eqOn_of_preconnected_of_frequently_eq
      ((dg.analyticOnNhd ov).mono Set.inter_subset_right)
      ((window_convex d).inter cv).isPreconnected hc
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [ht.eventually (mem_nhdsWithin_of_mem_nhds ((ou.inter ov).mem_nhds hc))]
      with x hx using he x hx.1 hx.2
  classical
  let H := U.piecewise f G
  have eU : Set.EqOn H f U := Set.piecewise_eqOn _ _ _
  have eV : Set.EqOn H G V := by
    intro z hz
    by_cases h : z ∈ U
    · exact (eU h).trans (agree ⟨h,hz⟩)
    · simp [H, h]
  have cover (z : ℂ) (hz : z ∈ ball (0:ℂ) (6*d)) : z ∈ U ∨ z ∈ V := by
    rw [mem_ball, dist_zero_right] at hz
    by_cases h : z.re < 3/4
    · exact Or.inl (mem_window.mpr ⟨by linarith,h⟩)
    · right
      apply mem_window.mpr
      simp only [sub_re, one_re]
      constructor <;> linarith [norm_sub_le (1:ℂ) z, norm_one (α := ℂ)]
  have h0 : (0:ℂ) ∈ U := mem_window.mpr (by simp; linarith)
  have h1 : (1:ℂ) ∈ V := show (1:ℂ) - 1 ∈ U by simpa
  rw [← show H 1 = g 0 by rw [eV h1]; simp [G], ← eU h0,
      ← (eU.eventuallyEq_of_mem (ou.mem_nhds h0)).deriv_eq]
  apply linear_error hd
  · intro z hz
    rcases cover z hz with hz|hz
    · exact ((hf.differentiableAt (ou.mem_nhds hz)).congr_of_eventuallyEq
        (eU.eventuallyEq_of_mem (ou.mem_nhds hz))).differentiableWithinAt
    · exact ((dg.differentiableAt (ov.mem_nhds hz)).congr_of_eventuallyEq
        (eV.eventuallyEq_of_mem (ov.mem_nhds hz))).differentiableWithinAt
  · intro z hz
    rcases cover z hz with hz|hz
    · rw [eU hz]; exact bf _ hz
    · rw [eV hz]; exact bg _ hz
