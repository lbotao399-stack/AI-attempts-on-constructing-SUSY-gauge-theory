import Mathlib

/-! # Schwartz functions: one increasing family of seminorms, smooth families, integrals of families

`sn m` is the supremum of the seminorms with weight and order at most `m`.
`continuous_family`: a jointly smooth family with locally uniform compact support is continuous into the Schwartz space. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology BoundedContinuousFunction

open MeasureTheory Filter

namespace SchwartzKernel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The supremum of the seminorms with weight and order at most `m`. -/
def sn (m : ℕ) : Seminorm ℂ 𝓢(V, ℂ) := (Finset.Iic (m, m)).sup (schwartzSeminormFamily ℂ V ℂ)

theorem sn_nonneg (m : ℕ) (f : 𝓢(V, ℂ)) : 0 ≤ sn m f := apply_nonneg _ _

theorem sn_mono {m n : ℕ} (h : m ≤ n) (f : 𝓢(V, ℂ)) : sn m f ≤ sn n f :=
  Finset.sup_mono (f := schwartzSeminormFamily ℂ V ℂ) (Finset.Iic_subset_Iic.mpr (Prod.mk_le_mk.mpr ⟨h, h⟩)) f

theorem pow_le_sn {m k n : ℕ} (hk : k ≤ m) (hn : n ≤ m) (f : 𝓢(V, ℂ)) (x : V) :
    (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ 2 ^ m * sn m f :=
  SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (m, m)) hk hn f x

theorem le_sn {m k n : ℕ} (hk : k ≤ m) (hn : n ≤ m) (f : 𝓢(V, ℂ)) (x : V) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ sn m f :=
  (SchwartzMap.le_seminorm ℂ k n f x).trans
    (Finset.le_sup (f := schwartzSeminormFamily ℂ V ℂ) (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hk, hn⟩)) f)

theorem norm_iteratedFDeriv_le_sn {m n : ℕ} (hn : n ≤ m) (f : 𝓢(V, ℂ)) (x : V) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ sn m f := by simpa using le_sn (Nat.zero_le m) hn f x

theorem norm_le_sn (m : ℕ) (f : 𝓢(V, ℂ)) (x : V) : ‖f x‖ ≤ sn m f := by
  simpa using norm_iteratedFDeriv_le_sn (Nat.zero_le m) f x

theorem sn_le {m : ℕ} {f : 𝓢(V, ℂ)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k ≤ m, ∀ n ≤ m, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ B) : sn m f ≤ B :=
  Seminorm.finset_sup_apply_le hB fun p hp => by
    obtain ⟨h1, h2⟩ := Prod.mk_le_mk.mp (Finset.mem_Iic.mp hp)
    exact SchwartzMap.seminorm_le_bound ℂ p.1 p.2 f hB (h _ h1 _ h2)

theorem continuous_sn (m : ℕ) : Continuous (sn (V := V) m) := by
  refine Seminorm.continuous_of_le (p := sn m) (q := ∑ i ∈ Finset.Iic (m, m), schwartzSeminormFamily ℂ V ℂ i) ?_
    (Seminorm.finset_sup_le_sum _ _)
  have e : ⇑(∑ i ∈ Finset.Iic (m, m), schwartzSeminormFamily ℂ V ℂ i) =
      fun f => ∑ i ∈ Finset.Iic (m, m), schwartzSeminormFamily ℂ V ℂ i f := by
    ext f
    exact (congrFun (map_sum (FunLike.coeAddMonoidHom (Seminorm ℂ 𝓢(V, ℂ)) 𝓢(V, ℂ) ℝ) _ _) f).trans (Finset.sum_apply _ _ _)
  rw [e]
  exact continuous_finsetSum _ fun i _ => (schwartz_withSeminorms ℂ V ℂ).continuous_seminorm i

theorem sup_le_sn (s : Finset (ℕ × ℕ)) : ∃ m, ∀ f : 𝓢(V, ℂ), s.sup (schwartzSeminormFamily ℂ V ℂ) f ≤ sn m f := by
  refine ⟨s.sup fun p => max p.1 p.2, fun f => Seminorm.finset_sup_apply_le (sn_nonneg _ _) fun p hp => ?_⟩
  have h := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
  exact Finset.le_sup (f := schwartzSeminormFamily ℂ V ℂ)
    (Finset.mem_Iic.mpr (Prod.le_def.mpr ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩)) f

/-- A continuous seminorm is bounded by one `sn m`. -/
theorem exists_sn (q : Seminorm ℂ 𝓢(V, ℂ)) (hq : Continuous q) : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ f, q f ≤ C * sn m f := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ V ℂ) q hq
  obtain ⟨m, hm⟩ := sup_le_sn (V := V) s
  exact ⟨C, m, C.2, fun f => (h f).trans (mul_le_mul_of_nonneg_left (hm f) C.2)⟩

theorem exists_sn_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (L : 𝓢(V, ℂ) →L[ℂ] F) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ f, ‖L f‖ ≤ C * sn m f :=
  exists_sn ((normSeminorm ℂ F).comp L.toLinearMap) (continuous_norm.comp L.continuous)

/-- A linear map into a normed space that is bounded by one `sn m`. -/
def clmOf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (A : 𝓢(V, ℂ) →ₗ[ℂ] F) (C : ℝ) (m : ℕ) (hC : 0 ≤ C)
    (h : ∀ f, ‖A f‖ ≤ C * sn m f) : 𝓢(V, ℂ) →L[ℂ] F :=
  SchwartzMap.mkCLMtoNormedSpace A A.map_add A.map_smul ⟨Finset.Iic (m, m), C, hC, h⟩

@[simp] theorem clmOf_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (A : 𝓢(V, ℂ) →ₗ[ℂ] F) (C : ℝ) (m : ℕ) (hC h)
    (f : 𝓢(V, ℂ)) : clmOf A C m hC h f = A f := rfl

/-! ## Smooth families -/

section Family

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem slice_eq (Γ : A × V → ℂ) (hΓ : ContDiff ℝ ∞ Γ) (n : ℕ) (a : A) (x : V) :
    iteratedFDeriv ℝ n (fun x => Γ (a, x)) x =
      (iteratedFDeriv ℝ n Γ (a, x)).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ A V := by
  have h : (fun x => Γ (a, x)) = (fun z => Γ (z + (a, 0))) ∘ ContinuousLinearMap.inr ℝ A V := by
    ext x; simp
  have c : ContDiff ℝ ∞ fun z : A × V => Γ (z + (a, 0)) := hΓ.comp (contDiff_id.add contDiff_const)
  rw [h, ContinuousLinearMap.iteratedFDeriv_comp_right _ c x (by exact_mod_cast le_top), iteratedFDeriv_comp_add_right]
  simp

theorem slice_continuous (Γ : A × V → ℂ) (hΓ : ContDiff ℝ ∞ Γ) (n : ℕ) :
    Continuous fun z : A × V => iteratedFDeriv ℝ n (fun x => Γ (z.1, x)) z.2 := by
  simp_rw [slice_eq Γ hΓ]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℂ)
    (fun _ : Fin n => ContinuousLinearMap.inr ℝ A V)).continuous.comp
    (hΓ.continuous_iteratedFDeriv (by exact_mod_cast le_top))

/-- A jointly smooth family with locally uniform compact support is continuous into the Schwartz space. -/
theorem continuous_family (Γ : A × V → ℂ) (hΓ : ContDiff ℝ ∞ Γ) (G : A → 𝓢(V, ℂ)) (hG : ∀ a x, G a x = Γ (a, x))
    (hs : ∀ a, ∃ K : Set V, IsCompact K ∧ ∀ᶠ b in 𝓝 a, ∀ x ∉ K, G b x = 0) : Continuous G := by
  have eq (a : A) : (G a : V → ℂ) = fun x => Γ (a, x) := funext (hG a)
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨K, hK, h0⟩ := hs a
  refine ((schwartz_withSeminorms ℂ V ℂ).tendsto_nhds G (G a)).mpr fun ⟨k, n⟩ ε hε => ?_
  have on : ∀ᶠ b in 𝓝 a, ∀ x ∈ K, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => Γ (b, x)) x -
      iteratedFDeriv ℝ n (fun x => Γ (a, x)) x‖ < ε / 2 := by
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    have c : Continuous fun z : A × V => ‖z.2‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => Γ (z.1, x)) z.2 -
        iteratedFDeriv ℝ n (fun x => Γ (a, x)) z.2‖ :=
      (continuous_snd.norm.pow k).mul ((slice_continuous Γ hΓ n).sub
        ((slice_continuous Γ hΓ n).comp (continuous_const.prodMk continuous_snd))).norm
    refine c.continuousAt.eventually_lt continuousAt_const ?_
    simpa using half_pos hε
  filter_upwards [on, h0] with b hb hb0
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k n _ (half_pos hε).le fun x => ?_) (half_lt_self hε)
  have e : iteratedFDeriv ℝ n (G b - G a : 𝓢(V, ℂ)) x =
      iteratedFDeriv ℝ n (fun x => Γ (b, x)) x - iteratedFDeriv ℝ n (fun x => Γ (a, x)) x := by
    rw [← eq, ← eq, sub_eq_add_neg, sub_eq_add_neg]
    have : ((G b + -G a : 𝓢(V, ℂ)) : V → ℂ) = (G b : V → ℂ) + (-(G a : V → ℂ)) := rfl
    have ha : ContDiffAt ℝ n (-(G a : V → ℂ)) x := ((G a).smooth n).neg.contDiffAt
    rw [this, iteratedFDeriv_add_apply ((G b).smooth n).contDiffAt ha, iteratedFDeriv_neg_apply]
  by_cases hx : x ∈ K
  · rw [e]; exact (hb x hx).le
  · have z : tsupport ((G b - G a : 𝓢(V, ℂ)) : V → ℂ) ⊆ K := by
      refine closure_minimal (fun y hy => ?_) hK.isClosed
      by_contra hyK
      exact hy (by simp [hb0 y hyK, h0.self_of_nhds y hyK])
    have : iteratedFDeriv ℝ n (G b - G a : 𝓢(V, ℂ)) x = 0 := by
      by_contra h
      exact hx (z (support_iteratedFDeriv_subset n h))
    rw [this]
    simp [(half_pos hε).le]

end Family

end SchwartzKernel
