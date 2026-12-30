import SchwartzKernel.Points
import SchwartzKernel.Reproduce
import SchwartzKernel.Multi

/-! # Products of tests are total, and the kernel theorem

`products_dense`: products of compactly supported one-point functions are total in the Schwartz functions of `k` points.
`exists_kernel`: a multilinear map of `k` one-point Schwartz functions into a Banach space that is bounded by a product of seminorms is one
continuous linear map of a Schwartz function of `k` points. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology Real
open MeasureTheory Filter Complex

namespace SchwartzKernel

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Products of compactly supported functions are total.** -/
theorem products_dense (k : ℕ) : Dense (Submodule.span ℂ {P : 𝓢(Fin k → E, ℂ) | ∃ f : Fin k → 𝓢(E, ℂ),
    (∀ j, HasCompactSupport (f j)) ∧ ∀ x, P x = ∏ j, f j (x j)} : Set 𝓢(Fin k → E, ℂ)) := by
  obtain ⟨g, hg, g1⟩ := exists_window E
  obtain ⟨κ, κ0, hκ⟩ := exists_scale E k
  set c : ℂ := (((√κ)⁻¹ : ℝ) : ℂ) with hc
  have c2 : c * c * κ = 1 := by
    rw [hc, ← ofReal_mul, ← mul_inv, Real.mul_self_sqrt κ0.le, ← ofReal_mul, inv_mul_cancel₀ κ0.ne', ofReal_one]
  set w : 𝓢(Pts E k, ℂ) := c • win g hg k with hw
  have w0 : HasCompactSupport w := (win_compact g hg).mul_left (f := fun _ => c)
  have w1 : ∫ x, w x * w x = 1 := by
    have r : ∫ x : Fin k → E, (c * c) * ∏ j, g (x j) * g (x j) = c * c := by
      rw [integral_const_mul, integral_fintype_prod_eq_prod (Fin k) fun _ (x : E) => g x * g x]
      simp only [g1, Finset.prod_const_one, mul_one]
    have h : ∫ x : Pts E k, (c * c) * ∏ j, g (x j) * g (x j) = κ * (c * c) :=
      (hκ fun x => (c * c) * ∏ j, g (x j) * g (x j)).trans (congrArg (fun t => (κ : ℂ) * t) r)
    rw [← c2, mul_comm _ (κ : ℂ), ← h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hw, SchwartzMap.smul_apply, win_apply, smul_eq_mul, Finset.prod_mul_distrib]; ring
  let T : 𝓢(Pts E k, ℂ) →L[ℂ] 𝓢(Fin k → E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee E k).symm
  have sur : Function.Surjective T := fun P =>
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee E k) P, by ext x; exact congrArg P ((ee E k).apply_symm_apply x)⟩
  refine (sur.denseRange.dense_image T.continuous (atoms_dense w w0 w1)).mono ?_
  rintro _ ⟨P, hP, rfl⟩
  have : T P ∈ (Submodule.span ℂ (Set.range (atom w))).map T.toLinearMap := Submodule.mem_map_of_mem hP
  rw [Submodule.map_span] at this
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  have e : T (atom w a) = c • T (atom (win g hg k) a) := by
    rw [← map_smul]; congr 1; ext x
    simp only [hw, atom_apply, SchwartzMap.smul_apply, smul_eq_mul, mul_assoc]
  change T (atom w a) ∈ _
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => atom g (a.1 j, a.2 j), fun j => ?_, fun x => ?_⟩)
  · have h : HasCompactSupport fun x => g (x - a.1 j) := hg.comp_homeomorph (Homeomorph.subRight (a.1 j))
    exact h.mul_right
  · exact atom_win g hg a ((ee E k).symm x)

variable {E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem atom_near (g : 𝓢(E, ℂ)) (hg : HasCompactSupport g) (m : ℕ) (a₀ : E × E) :
    Tendsto (fun a => sn m (atom g a - atom g a₀)) (𝓝 a₀) (𝓝 0) := by
  have h : Continuous fun a => sn m (atom g a - atom g a₀) := (continuous_sn m).comp ((continuous_atom g hg).sub continuous_const)
  simpa using h.tendsto a₀

/-- **The kernel theorem** for Schwartz functions and values in a Banach space. -/
theorem exists_kernel {k : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (W : MultilinearMap ℂ (fun _ : Fin k => 𝓢(E, ℂ)) H) (C : ℝ) (hC : 0 ≤ C) (m : ℕ) (hW : ∀ f, ‖W f‖ ≤ C * ∏ j, sn m (f j)) :
    ∃ Φ : 𝓢(Fin k → E, ℂ) →L[ℂ] H, ∀ (f : Fin k → 𝓢(E, ℂ)) (P : 𝓢(Fin k → E, ℂ)), (∀ x, P x = ∏ j, f j (x j)) → Φ P = W f := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨g, hg, g1⟩ := exists_window E
  obtain ⟨κ, κ0, hκ⟩ := exists_scale E k
  have he := atom_near g hg m
  have cW := multi_continuous (sn m) (atom g) he W C hW
  obtain ⟨C₁, h1, hat⟩ := atom_bound g m
  obtain ⟨C₂, n, h2, ham⟩ := amb_bound (win g hg k) ((m + dm E) * k)
  -- the bound of the integrand
  have bd (Q : 𝓢(Pts E k, ℂ)) (a : Fin k → E × E) :
      ‖amb (win g hg k) Q (join a) • W fun j => atom g (a j)‖ ≤ (C * C₁ ^ k * C₂ * sn n Q) * ∏ j, (wt (a j) ^ dm E)⁻¹ := by
    have p0 : 0 < ∏ j, wt (a j) ^ dm E := Finset.prod_pos fun j _ => pow_pos (wt_pos _) _
    have b1 : ‖W fun j => atom g (a j)‖ ≤ C * (C₁ ^ k * ∏ j, wt (a j) ^ m) := by
      refine (hW _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      calc _ ≤ ∏ j, C₁ * wt (a j) ^ m := Finset.prod_le_prod (fun j _ => sn_nonneg _ _) fun j _ => hat _
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    have b2 : (∏ j, wt (a j) ^ m) * (∏ j, wt (a j) ^ dm E) ≤ wt (join a) ^ ((m + dm E) * k) := by
      rw [← Finset.prod_mul_distrib]
      calc _ ≤ ∏ _j : Fin k, wt (join a) ^ (m + dm E) := Finset.prod_le_prod (fun j _ => by have := wt_pos (a j); positivity) fun j _ => by
            rw [← pow_add]; exact pow_le_pow_left₀ (wt_pos _).le (wt_le_join a j) _
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    rw [norm_smul, Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ p0]
    calc _ ≤ ‖amb (win g hg k) Q (join a)‖ * (C * (C₁ ^ k * ∏ j, wt (a j) ^ m)) * ∏ j, wt (a j) ^ dm E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b1 (norm_nonneg _)) p0.le
      _ = C * C₁ ^ k * (((∏ j, wt (a j) ^ m) * ∏ j, wt (a j) ^ dm E) * ‖amb (win g hg k) Q (join a)‖) := by ring
      _ ≤ C * C₁ ^ k * (wt (join a) ^ ((m + dm E) * k) * ‖amb (win g hg k) Q (join a)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b2 (norm_nonneg _)) (by positivity)
      _ ≤ C * C₁ ^ k * (C₂ * sn n Q) := mul_le_mul_of_nonneg_left (ham Q _) (by positivity)
      _ = _ := by ring
  have iw : Integrable fun a : Fin k → E × E => ∏ j, (wt (a j) ^ dm E)⁻¹ := Integrable.fintype_prod fun _ => integrable_wt
  have int (Q : 𝓢(Pts E k, ℂ)) : Integrable fun a : Fin k → E × E => amb (win g hg k) Q (join a) • W fun j => atom g (a j) := by
    haveI : SecondCountableTopologyEither (Fin k → E × E) H := secondCountableTopologyEither_of_left _ _
    exact (iw.const_mul _).mono' (((continuous_amb _ Q).comp continuous_join).smul cW).aestronglyMeasurable (Eventually.of_forall (bd Q))
  let A : 𝓢(Pts E k, ℂ) →ₗ[ℂ] H :=
    { toFun := fun Q => ∫ a : Fin k → E × E, amb (win g hg k) Q (join a) • W fun j => atom g (a j)
      map_add' := fun Q R => by
        rw [← integral_add (int Q) (int R)]
        exact integral_congr_ae (Eventually.of_forall fun a => by simp only [amb_add, add_smul])
      map_smul' := fun c Q => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun a => by simp only [amb_smul, mul_smul]) }
  set I := ∫ a : Fin k → E × E, ∏ j, (wt (a j) ^ dm E)⁻¹ with hI
  have I0 : 0 ≤ I := integral_nonneg fun a => Finset.prod_nonneg fun j _ => inv_nonneg.mpr (pow_nonneg (wt_pos _).le _)
  let B : 𝓢(Pts E k, ℂ) →L[ℂ] H := clmOf A (C * C₁ ^ k * C₂ * I) n (by positivity) fun Q => by
    refine (norm_integral_le_of_norm_le (iw.const_mul _) (Eventually.of_forall (bd Q))).trans_eq ?_
    rw [integral_const_mul]; ring
  refine ⟨((κ : ℂ)⁻¹) • B.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee E k)), fun f P hP => ?_⟩
  set Q : 𝓢(Pts E k, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee E k) P with hQ
  have rep (j : Fin k) : Rep (sn m) (atom g) H (amb g (f j)) (f j) := by
    refine ⟨continuous_amb g (f j), ?_, fun L ⟨C, hC, hL⟩ => reproduce g hg (f j) g1 (clmOf L C m hC hL)⟩
    refine (integrable_sn g hg (f j) m).congr (Eventually.of_forall fun a => ?_)
    exact map_smul_eq_mul _ _ _
  have main := multi_integral (sn m) (atom g) he W C hC hW (fun j => amb g (f j)) f rep
  change ((κ : ℂ)⁻¹) • ∫ a : Fin k → E × E, amb (win g hg k) Q (join a) • W (fun j => atom g (a j)) = W f
  have e : ∀ a : Fin k → E × E, amb (win g hg k) Q (join a) = κ * ∏ j, amb g (f j) (a j) := amb_win g hg hκ f Q fun x => hP _
  simp_rw [e, mul_smul]
  rw [integral_smul, main, smul_smul, inv_mul_cancel₀ (by exact_mod_cast κ0.ne'), one_smul]

end SchwartzKernel
