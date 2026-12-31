import TargetReconstruction.VacuumSectors.Nodes
import TargetReconstruction.Reconstruction.TubeShift

namespace TargetReconstruction.Donor.Back
open MeasureTheory Filter Complex Set GoT LatticeGap
open scoped ContDiff InnerProductSpace Topology
noncomputable section

variable {k : ℕ}

/-- The target approach to the boundary in donor coordinates. -/
def path (x : Fin k → E4) (w : ℂ) : Fin k → Fin 4 → ℂ :=
  fun j μ => (x j μ : ℂ) + if μ = 0 then w * ((j.val : ℂ) - k) else 0

/-- The path differs from the donor path by a translation. -/
theorem path_eq (x : Fin k → E4) (w : ℂ) :
    path x w = fun j => pt x w j + fun μ => if μ = 0 then -(w * k) else 0 := by
  funext j μ
  by_cases h : μ = 0
  · simp [path, pt, h]; ring
  · simp [path, pt, h]

/-- The path stays in the tube in the upper half plane. -/
theorem path_mem (x : Fin k → E4) {w : ℂ} (hw : w ∈ upper) : path x w ∈ tube k := by
  rw [path_eq]
  intro i j h
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  exact pt_mem x hw i j h

/-- The path depends continuously on the real points and the parameter. -/
private theorem path_cont : Continuous fun p : (Fin k → E4) × ℂ => path p.1 p.2 := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  by_cases h : μ = 0 <;> simp only [path, h, if_true, if_false] <;> fun_prop

/-- The path depends holomorphically on the parameter. -/
private theorem path_diff (x : Fin k → E4) : Differentiable ℂ (path x) := by
  refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
  by_cases h : μ = 0 <;> simp only [path, h, if_true, if_false] <;> fun_prop

/-- Products of compactly supported tests separate continuous functions. -/
private theorem separated {f : (Fin k → E4) → ℂ} (cf : Continuous f)
    (smear : ∀ h : Fin k → Test, (∀ j, HasCompactSupport (h j)) →
      ∫ x, f x * ∏ j, h j (x j) = 0) (x₀ : Fin k → E4) : f x₀ = 0 := by
  by_contra v0
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.continuousAt_iff.mp (cf.continuousAt (x := x₀)) (‖f x₀‖ / 2)
    (half_pos (norm_pos_iff.mpr v0))
  let b (j : Fin k) : ContDiffBump (x₀ j) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have bc (j) : HasCompactSupport fun y => ((b j y : ℝ) : ℂ) :=
    (b j).hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  let h (j : Fin k) : Test := (bc j).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((b j).contDiff (n := ⊤)))
  have hb (j y) : h j y = ((b j y : ℝ) : ℂ) := rfl
  have z := smear h bc
  have pr (x : Fin k → E4) : ∏ j, h j (x j) = ((∏ j, b j (x j) : ℝ) : ℂ) := by
    simp only [hb, Complex.ofReal_prod]
  simp only [pr] at z
  refine v0 (peak volume (f := f) (φ := fun x => ∏ j, b j (x j))
    (fun x => Finset.prod_nonneg fun j _ => (b j).nonneg)
    (Integrable.fintype_prod fun j => (b j).integrable) ?_ ?_ (fun x hx => ?_) z)
  · simp only [← pr]
    refine (cf.mul (continuous_finsetProd _ fun j _ => (h j).continuous.comp (continuous_apply j))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left ?_)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun j => (bc j).isCompact)
      fun x hx j _ => subset_tsupport _ fun h' => hx ?_
    exact Finset.prod_eq_zero (Finset.mem_univ j) h'
  · have e := integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := Fin k) (E := fun _ => E4)
      (μ := fun _ => volume) (fun j y => b j y)
    exact lt_of_lt_of_eq (Finset.prod_pos fun j _ => (b j).integral_pos) e.symm
  · rw [← dist_eq_norm]
    refine (hρ ((dist_pi_lt_iff ρ0).mpr fun j => ?_)).le
    have : x j ∈ Function.support (b j) := (Finset.prod_ne_zero_iff.mp hx) j (Finset.mem_univ j)
    rwa [(b j).support_eq] at this

/-- Vanishing boundary values force vanishing along the slice at parameter i. -/
private theorem slice {D : (Fin k → Fin 4 → ℂ) → ℂ} (hD : DifferentiableOn ℂ D (tube k))
    (h0 : ∀ h : Fin k → Test, (∀ j, HasCompactSupport (h j)) →
      Tendsto (fun ε : ℝ => ∫ x : Fin k → E4, D (path x (ε * I)) * ∏ j, h j (x j)) (𝓝[>] 0) (𝓝 0))
    (x₀ : Fin k → E4) : D (path x₀ I) = 0 := by
  have Kc : ContinuousOn (fun p : (Fin k → E4) × ℂ => D (path p.1 p.2)) (univ ×ˢ upper) :=
    hD.continuousOn.comp path_cont.continuousOn fun p hp => path_mem p.1 hp.2
  have Kd (x : Fin k → E4) : DifferentiableOn ℂ (fun w => D (path x w)) upper :=
    hD.comp (path_diff x).differentiableOn fun w hw => path_mem x hw
  refine separated (f := fun x => D (path x I))
    (Kc.comp_continuous (f := fun x => (x, I)) (by fun_prop) fun x => ⟨mem_univ _, by simp [upper]⟩)
    (fun h hh => ?_) x₀
  have hc : Continuous fun x : Fin k → E4 => ∏ j, h j (x j) :=
    continuous_finsetProd _ fun j _ => (h j).continuous.comp (continuous_apply j)
  have hs : HasCompactSupport fun x : Fin k → E4 => ∏ j, h j (x j) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun j => (hh j).isCompact)
      fun x hx j _ => subset_tsupport _ fun h' => hx ?_
    exact Finset.prod_eq_zero (Finset.mem_univ j) h'
  refine radial_unique (g := fun w => ∫ x : Fin k → E4, D (path x w) * ∏ j, h j (x j))
    (fun w hw => (holo_int volume upper_open (fun x w => D (path x w)) Kc Kd _ hc hs
      hw).differentiableAt.differentiableWithinAt) (fun s => ?_) (w := I) (by simp)
  let v (j : Fin k) : E4 := EuclideanSpace.single 0 (s * (j.val - (k : ℝ)))
  have := h0 (fun j => (h j).compSubConstCLM ℂ (v j)) fun j =>
    (hh j).comp_homeomorph (Homeomorph.subRight (v j))
  refine this.congr fun ε => ?_
  rw [← integral_add_right_eq_self _ v]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right]
  congr 2
  funext j μ
  by_cases hμ : μ = 0
  · subst hμ; simp [path, v]; ring
  · simp [path, v, hμ]

/-- The slice determines the function along every complex line through it. -/
theorem path_unique {D : (Fin k → Fin 4 → ℂ) → ℂ} (hD : DifferentiableOn ℂ D (tube k))
    (h0 : ∀ h : Fin k → Test, (∀ j, HasCompactSupport (h j)) →
      Tendsto (fun ε : ℝ => ∫ x : Fin k → E4, D (path x (ε * I)) * ∏ j, h j (x j)) (𝓝[>] 0) (𝓝 0)) :
    EqOn D 0 (tube k) := by
  intro z hz
  let x : Fin k → E4 := fun j => WithLp.toLp 2 fun μ => (z j μ).re
  let y : Fin k → Fin 4 → ℂ := fun j μ => (((z j μ).im -
    if μ = 0 then (j.val : ℝ) - k else 0 : ℝ) : ℂ)
  have e : path x I + I • y = z := by
    funext j μ
    by_cases hμ : μ = 0 <;> apply Complex.ext <;> simp [path, x, y, hμ]
  rw [← e]
  refine Recon.Plane.on_line tube_open tube_convex hD _ y (path_mem x (by simp [upper])) I
    (by rwa [e]) (Eventually.of_forall fun t => ?_)
  have a : path x I + (t : ℂ) • y =
      path (fun j => x j + WithLp.toLp 2 fun μ => t * (y j μ).re) I := by
    funext j μ
    simp only [path, Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply, y, Complex.ofReal_re]
    push_cast
    ring
  rw [a]
  exact slice hD h0 _

end
end TargetReconstruction.Donor.Back
