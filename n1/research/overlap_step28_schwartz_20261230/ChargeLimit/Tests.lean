import ChargeLimit.Rates
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
A common localization for every letter of a word, with rapid error in *every*
Schwartz seminorm. The bump argument adapts the fixed-ratio observation of
Step18.Canonical.cutoff_error_seminorm_rate (PR 2091) to single insertions,
a sublinear radius, arbitrary loss powers and conjugated tests.
-/
noncomputable section
open Filter
open scoped Topology ContDiff SchwartzMap
namespace ChargeLimit

abbrev X := EuclideanSpace ℝ (Fin 4)
abbrev Test := 𝓢(X, ℂ)
abbrev jet (i j : ℕ) := SchwartzMap.seminorm ℂ i j (E := X) (F := ℂ)

def mirror (f : Test) : Test := f.postcompCLM Complex.conjCLE.toContinuousLinearMap
@[simp] lemma mirror_apply (f : Test) (x : X) : mirror f x = star (f x) := rfl

@[simp] lemma mirror_mirror (f : Test) : mirror (mirror f) = f := by
  ext x
  simp

lemma mirror_support (f : Test) : tsupport (mirror f) = tsupport f := by
  have he : Function.support (mirror f) = Function.support f := by
    ext x
    simp [Function.mem_support]
  exact congrArg closure he

lemma jet_mirror_le (i j : ℕ) (f : Test) : jet i j (mirror f) ≤ jet i j f := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (apply_nonneg _ _)
  intro x
  change ‖x‖^i * ‖iteratedFDeriv ℝ j (Complex.conjLIE ∘ ⇑f) x‖ ≤ _
  rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
  exact f.le_seminorm ℂ i j x

@[simp] lemma jet_mirror (i j : ℕ) (f : Test) : jet i j (mirror f) = jet i j f :=
  le_antisymm (jet_mirror_le ..) (by simpa using jet_mirror_le i j (mirror f))

def bump (n : ℕ) : ContDiffBump (0 : X) where
  rIn := radius n
  rOut := 2 * radius n
  rIn_pos := radius_pos n
  rIn_lt_rOut := by linarith [radius_pos n]

def cut (n : ℕ) (f : Test) : Test :=
  (((bump n).hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).mul_right
    (f' := ⇑f)).toSchwartzMap
      (((Complex.ofRealCLM.contDiff).comp (bump n).contDiff).mul (f.smooth ⊤))

@[simp] theorem cut_apply (n : ℕ) (f : Test) (x : X) :
    cut n f x = (bump n x : ℂ) * f x := rfl

theorem mirror_cut (n : ℕ) (f : Test) : mirror (cut n f) = cut n (mirror f) := by
  ext x
  simp [star_mul']

theorem cut_support (n : ℕ) (f : Test) :
    tsupport (cut n f) ⊆ Metric.closedBall 0 (2 * radius n) := by
  have hs : Function.support (cut n f) ⊆ Function.support (bump n) := by
    intro x hx
    exact fun h => hx (by simp [h])
  exact (closure_mono hs).trans (le_of_eq (bump n).tsupport_eq)

theorem cut_one (n : ℕ) (f : Test) (x : X) (hx : ‖x‖ ≤ radius n) : cut n f x = f x := by
  have h : bump n x = 1 := (bump n).one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall, dist_zero_right, bump] using hx)
  simp [h]

private def window (n : ℕ) : X → ℂ := fun x => (bump n x : ℂ)
private lemma window_smooth (n : ℕ) : ContDiff ℝ ∞ (window n) :=
  (Complex.ofRealCLM.contDiff).comp (bump n).contDiff

private theorem window_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖iteratedFDeriv ℝ j (window n) x‖ ≤ C := by
  let f : Test := ((bump 0).hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ))
    (by simp)).toSchwartzMap (window_smooth 0)
  refine ⟨jet 0 j f, apply_nonneg _ _, fun n x => ?_⟩
  let L : X →L[ℝ] X := (radius n)⁻¹ • ContinuousLinearMap.id ℝ X
  have hL : ‖L‖ ≤ 1 := by
    unfold L
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (radius_pos n))]
    exact mul_le_one₀ (inv_le_one_of_one_le₀ (radius_one n)) (norm_nonneg _)
      ContinuousLinearMap.norm_id_le
  have he : window n = (⇑f) ∘ L := by
    funext y
    change (bump n y : ℂ) = (bump 0 ((radius n)⁻¹ • y) : ℂ)
    rw [(bump n).apply, (bump 0).apply]
    have hz : radius 0 = 1 := by simp [radius, length]
    have hc : 2 * radius n / radius n = 2 := mul_div_cancel_right₀ _ (radius_pos n).ne'
    simp [bump, hz, hc]
  rw [he, L.iteratedFDeriv_comp_right (f.smooth ⊤) x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans
    (f.norm_iteratedFDeriv_le_seminorm ℂ j _)

lemma cut_bounded (i j : ℕ) (f : Test) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n, jet i j (cut n f) ≤ A := by
  choose C hC hc using window_bound
  refine ⟨∑ p ∈ Finset.range (j+1), (j.choose p:ℝ) * C p * jet i (j-p) f, ?_, ?_⟩
  · exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC p)) (apply_nonneg _ _)
  intro n
  apply SchwartzMap.seminorm_le_bound _ _ _ _
    (Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC p)) (apply_nonneg _ _))
  intro x
  have ht := norm_iteratedFDeriv_mul_le (window_smooth n) (f.smooth ⊤) x
    (n := j) (by exact_mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg x) i)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  calc
    _ = (j.choose p : ℝ) * ‖iteratedFDeriv ℝ p (window n) x‖ *
        (‖x‖^i * ‖iteratedFDeriv ℝ (j-p) f x‖) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hc p n x) (Nat.cast_nonneg _))
      (f.le_seminorm ℂ i (j-p) x) (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hC p))

private theorem cut_flat (n j : ℕ) (f : Test) (x : X) (hx : ‖x‖ < radius n) :
    iteratedFDeriv ℝ j (⇑(cut n f - f)) x = 0 := by
  have he : (⇑(cut n f - f) : X → ℂ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    change ‖y‖ < radius n at hy
    change cut n f y - f y = 0
    exact sub_eq_zero.mpr (cut_one n f y hy.le)
  simpa only [iteratedFDeriv_zero, Pi.zero_apply] using (he.iteratedFDeriv ℝ j).eq_of_nhds

/-- Four extra spatial weights pay for each full power of the charge length. -/
theorem cut_rapid (i j : ℕ) (f : Test) :
    Rapid fun n => jet i j (cut n f - f) := by
  intro k
  obtain ⟨A,hA,h⟩ := cut_bounded (i + 4*k) j f
  let C := A + jet (i+4*k) j f
  have hc : 0 ≤ C := add_nonneg hA (apply_nonneg _ _)
  refine ⟨C,hc,fun n => ?_⟩
  have hL := pow_pos (length_pos n) k
  rw [mul_comm, ← le_div_iff₀ hL]
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (div_nonneg hc hL.le)
  intro x
  by_cases hx : ‖x‖ < radius n
  · rw [cut_flat n j f x hx, norm_zero, mul_zero]
    exact div_nonneg hc hL.le
  rw [le_div_iff₀ hL]
  calc
    _ ≤ ‖x‖^i * ‖iteratedFDeriv ℝ j (⇑(cut n f - f)) x‖ * ‖x‖^(4*k) := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (length_pos _).le ((radius_four n).symm.le.trans
          (pow_le_pow_left₀ (radius_pos n).le (le_of_not_gt hx) 4)) k) (by positivity)
    _ = ‖x‖^(i+4*k) * ‖iteratedFDeriv ℝ j (⇑(cut n f - f)) x‖ := by rw [pow_add]; ring
    _ ≤ jet (i+4*k) j (cut n f - f) := SchwartzMap.le_seminorm ℂ _ _ _ _
    _ ≤ C := (map_sub_le_add (jet _ _) _ _).trans (add_le_add_left (h n) _)

end ChargeLimit
