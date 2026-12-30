import SchwartzKernel.Amb
import SchwartzKernel.Compact

/-! # Atoms of several points

On `k` points use the window `∏ g (x j)`. Its atoms are products of one-point atoms, and the transform of a product is the product of the
transforms, up to the constant `κ` that compares the Euclidean volume with the product volume. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology InnerProductSpace Real

open MeasureTheory Filter Complex

namespace SchwartzKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}

/-- The `k` points as one Euclidean space. -/
abbrev Pts (E : Type*) [NormedAddCommGroup E] (k : ℕ) := PiLp 2 fun _ : Fin k => E

instance [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : BorelSpace (Pts E k) :=
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  PiLp.borelSpace 2

/-- The identity map from the Euclidean norm to the maximum norm. -/
def ee (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) : Pts E k ≃L[ℝ] (Fin k → E) :=
  PiLp.continuousLinearEquiv 2 ℝ fun _ => E

theorem ee_apply (x : Pts E k) (j : Fin k) : ee E k x j = x j := rfl

theorem wave_pts (ξ x : Pts E k) : wave ξ x = ∏ j, wave (ξ j) (x j) := by
  simp only [wave]
  rw [← Complex.exp_sum, PiLp.inner_apply, ← Finset.sum_mul, Finset.mul_sum]
  push_cast; rfl

/-- The product window. -/
def win (g : 𝓢(E, ℂ)) (hg : HasCompactSupport g) (k : ℕ) : 𝓢(Pts E k, ℂ) :=
  ofCompact (fun x => ∏ j, g (x j))
    (contDiff_prod fun j _ => (g.smooth ⊤).comp ((contDiff_apply ℝ E j).comp (ee E k).contDiff))
    (by
      have h : HasCompactSupport fun x : Fin k → E => ∏ j, g (x j) :=
        HasCompactSupport.intro (K := Set.univ.pi fun _ => tsupport g) (isCompact_univ_pi fun _ => hg) fun x hx => by
          simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
          obtain ⟨j, hj⟩ := hx
          exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport hj)
      exact h.comp_homeomorph (ee E k).toHomeomorph)

theorem win_apply (g : 𝓢(E, ℂ)) (hg : HasCompactSupport g) (x : Pts E k) : win g hg k x = ∏ j, g (x j) := rfl

theorem win_compact (g : 𝓢(E, ℂ)) (hg : HasCompactSupport g) : HasCompactSupport (win g hg k) := by
  have h : HasCompactSupport fun x : Fin k → E => ∏ j, g (x j) :=
    HasCompactSupport.intro (K := Set.univ.pi fun _ => tsupport g) (isCompact_univ_pi fun _ => hg) fun x hx => by
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨j, hj⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport hj)
  exact h.comp_homeomorph (ee E k).toHomeomorph

theorem atom_win (g : 𝓢(E, ℂ)) (hg : HasCompactSupport g) (a : Pts E k × Pts E k) (x : Pts E k) :
    atom (win g hg k) a x = ∏ j, atom g (a.1 j, a.2 j) (x j) := by
  simp only [atom_apply, win_apply, wave_pts, Finset.prod_mul_distrib, PiLp.sub_apply]

/-- The arguments of all points as one argument in phase space. -/
def join (a : Fin k → E × E) : Pts E k × Pts E k := ((ee E k).symm fun j => (a j).1, (ee E k).symm fun j => (a j).2)

theorem join_fst (a : Fin k → E × E) (j : Fin k) : (join a).1 j = (a j).1 := rfl

theorem join_snd (a : Fin k → E × E) (j : Fin k) : (join a).2 j = (a j).2 := rfl

theorem continuous_join : Continuous (join : (Fin k → E × E) → _) :=
  ((ee E k).symm.continuous.comp (continuous_pi fun j => (continuous_apply j).fst)).prodMk
    ((ee E k).symm.continuous.comp (continuous_pi fun j => (continuous_apply j).snd))

theorem wt_le_join (a : Fin k → E × E) (j : Fin k) : wt (a j) ≤ wt (join a) := by
  have h1 : ‖(a j).1‖ ≤ ‖(join a).1‖ := PiLp.norm_apply_le (join a).1 j
  have h2 : ‖(a j).2‖ ≤ ‖(join a).2‖ := PiLp.norm_apply_le (join a).2 j
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Euclidean volume is a positive multiple of the product volume. -/
theorem exists_scale (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) : ∃ κ : ℝ, 0 < κ ∧ ∀ F : (Fin k → E) → ℂ, ∫ x : Pts E k, F (ee E k x) = κ * ∫ x, F x := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  set μ : Measure (Fin k → E) := (volume : Measure (Pts E k)).map (ee E k) with hμ
  haveI : μ.IsAddHaarMeasure := (ee E k).isAddHaarMeasure_map volume
  refine ⟨(μ.addHaarScalarFactor volume : ℝ), by exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume, fun F => ?_⟩
  have h : ∫ y, F y ∂μ = ∫ x : Pts E k, F (ee E k x) := (ee E k).toHomeomorph.measurableEmbedding.integral_map F
  have h' : ∫ y, F y ∂μ = ∫ y, F y ∂(μ.addHaarScalarFactor volume • (volume : Measure (Fin k → E))) :=
    congrArg (fun ν : Measure (Fin k → E) => ∫ y, F y ∂ν) (Measure.isAddLeftInvariant_eq_smul μ volume)
  rw [← h, h', integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

/-- The transform of a product of one-point functions. -/
theorem amb_win (g : 𝓢(E, ℂ)) (hg : HasCompactSupport g) {κ : ℝ}
    (hκ : ∀ F : (Fin k → E) → ℂ, ∫ x : Pts E k, F (ee E k x) = κ * ∫ x, F x) (f : Fin k → 𝓢(E, ℂ)) (Q : 𝓢(Pts E k, ℂ))
    (hQ : ∀ x : Pts E k, Q x = ∏ j, f j (x j)) (a : Fin k → E × E) : amb (win g hg k) Q (join a) = κ * ∏ j, amb g (f j) (a j) := by
  have h := hκ fun x => ∏ j, f j (x j) * g (x j - (a j).1) * wave (-(a j).2) (x j)
  rw [integral_fintype_prod_volume_eq_prod fun j (x : E) => f j x * g (x - (a j).1) * wave (-(a j).2) x] at h
  simp only [← amb_eq] at h
  rw [← h, amb_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hQ, win_apply, wave_pts, ee_apply, Finset.prod_mul_distrib, PiLp.sub_apply, PiLp.neg_apply, join_fst, join_snd]

end SchwartzKernel
