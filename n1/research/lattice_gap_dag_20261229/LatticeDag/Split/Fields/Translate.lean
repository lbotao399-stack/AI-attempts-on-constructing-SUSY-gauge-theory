import LatticeDag.Split.Fields.PLimits

/-!
# From translations by the mesh to all translations

OA overlap_schedule_translations_dec26.md §3: take lattice vectors `v_N → v` and use the bound that is uniform in the tests.
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit
open scoped ContDiff

/-- `a d` for integers `d`. -/
def meshVec (a : ℝ) (d : Fin 4 → ℤ) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => a * d μ

theorem shiftT_apply (v : E4) (f : Test) (x : E4) : shiftT v f x = f (x - v) := rfl

theorem shiftT_zero (f : Test) : shiftT 0 f = f := by ext x; rw [shiftT_apply, sub_zero]

theorem tsupport_shiftT (v : E4) (f : Test) : tsupport (shiftT v f) = (fun x => x - v) ⁻¹' tsupport f :=
  (tsupport_comp_eq_preimage (g := f) (Homeomorph.subRight v))

/-- Nearest vectors of the mesh. -/
theorem exists_mesh {a : ℕ → ℝ} (ha : ∀ N, 0 < a N) (hl : Tendsto a atTop (𝓝 0)) (v : E4) :
    ∃ d : ℕ → Fin 4 → ℤ, Tendsto (fun N => meshVec (a N) (d N)) atTop (𝓝 v) := by
  refine ⟨fun N μ => ⌊v μ / a N⌋, ?_⟩
  have h : ∀ μ, Tendsto (fun N => a N * (⌊v μ / a N⌋ : ℝ)) atTop (𝓝 (v μ)) := fun μ => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hl)
    have p := ha N
    have h1 := Int.floor_le (v μ / a N)
    have h2 := Int.lt_floor_add_one (v μ / a N)
    rw [le_div_iff₀ p] at h1
    rw [div_lt_iff₀ p] at h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have := (PiLp.continuous_equiv_symm 2 (fun _ : Fin 4 => ℝ)).tendsto (fun μ => v μ)
  exact (this.comp (tendsto_pi_nhds.2 h))

/-- Translations are continuous in each Schwartz seminorm, for a test with compact support. -/
theorem shift_close {f : Test} (hf : HasCompactSupport f) {u : ℕ → E4} (hu : Tendsto u atTop (𝓝 0)) (p : ℕ × ℕ) :
    Tendsto (fun N => schwartzSeminormFamily ℂ E4 ℂ p (shiftT (u N) f - f)) atTop (𝓝 0) := by
  obtain ⟨k, l⟩ := p
  obtain ⟨ρ, hρ⟩ := hf.isCompact.isBounded.subset_closedBall 0
  set M := SchwartzMap.seminorm ℂ 0 (l + 1) f
  have key : ∀ᶠ N in atTop, schwartzSeminormFamily ℂ E4 ℂ (k, l) (shiftT (u N) f - f) ≤ (|ρ| + 1) ^ k * (M * ‖u N‖) := by
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 hu).eventually_lt_const one_pos] with N hN
    refine SchwartzMap.seminorm_le_bound ℂ k l _ (by positivity) fun x => ?_
    have hd : iteratedFDeriv ℝ l (⇑(shiftT (u N) f - f)) x = iteratedFDeriv ℝ l f (x - u N) - iteratedFDeriv ℝ l f x := by
      have h1 : (⇑(shiftT (u N) f - f) : E4 → ℂ) = (fun y => f (y - u N)) - ⇑f := rfl
      have h2 : ContDiffAt ℝ l (fun y => f (y - u N)) x := ((f.smooth l).comp (contDiff_id.sub contDiff_const)).contDiffAt
      rw [h1, iteratedFDeriv_sub_apply h2 (f.smooth l).contDiffAt, iteratedFDeriv_comp_sub]
    rw [hd]
    by_cases hx : ‖x‖ ≤ |ρ| + 1
    · refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) ?_ (norm_nonneg _) (by positivity)
      have hdiff : ∀ y ∈ (Set.univ : Set E4), DifferentiableAt ℝ (iteratedFDeriv ℝ l f) y := fun y _ =>
        ((f.smooth (l + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self l)) y
      have hb : ∀ y ∈ (Set.univ : Set E4), ‖fderiv ℝ (iteratedFDeriv ℝ l f) y‖ ≤ M := fun y _ => by
        rw [norm_fderiv_iteratedFDeriv]
        have := SchwartzMap.le_seminorm ℂ 0 (l + 1) f y
        rwa [pow_zero, one_mul] at this
      have := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hb (Set.mem_univ x) (Set.mem_univ (x - u N))
      rwa [sub_sub_cancel_left, norm_neg] at this
    · push_neg at hx
      have z : ∀ y, |ρ| < ‖y‖ → iteratedFDeriv ℝ l f y = 0 := fun y hy => by
        refine Classical.not_not.1 fun n => ?_
        have := hρ (support_iteratedFDeriv_subset l n)
        rw [mem_closedBall_zero_iff] at this
        exact absurd (this.trans (le_abs_self ρ)) (not_le.2 hy)
      have h1 : |ρ| < ‖x - u N‖ := by have := norm_sub_norm_le x (u N); linarith
      rw [z _ h1, z _ (by linarith), sub_zero, norm_zero, mul_zero]
      positivity
  refine squeeze_zero' (Eventually.of_forall fun N => apply_nonneg _ _) key ?_
  have := ((tendsto_zero_iff_norm_tendsto_zero.1 hu).const_mul M).const_mul ((|ρ| + 1) ^ k)
  simpa using this

/-- A bound that is uniform in the tests: close tests give close values. -/
theorem close {Λ : Fam} (hM : Multi Λ) {i k : ℕ} {V : Fin k → Label} {K : Fin k → Set E4} {s : Finset (ℕ × ℕ)} {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ᶠ N in atTop, ∀ f, InBox K f → ‖Λ i N k V f‖ ≤ C * semi s f) {g : ℕ → Fin k → Test} {f : Fin k → Test}
    (hg : ∀ᶠ N in atTop, InBox K (g N)) (hf : InBox K f)
    (hl : ∀ j p, Tendsto (fun N => schwartzSeminormFamily ℂ E4 ℂ p (g N j - f j)) atTop (𝓝 0)) :
    Tendsto (fun N => Λ i N k V (g N) - Λ i N k V f) atTop (𝓝 0) := by
  classical
  let F : Finset (Fin k) → ℕ → Fin k → Test := fun S N j => if j ∈ S then g N j else f j
  let e : Fin k → ℕ → ℝ := fun j N => ∑ p ∈ s, schwartzSeminormFamily ℂ E4 ℂ p (g N j - f j)
  have he : ∀ j, Tendsto (e j) atTop (𝓝 0) := fun j => by
    have := tendsto_finset_sum s fun p _ => hl j p
    simpa using this
  have hsup : ∀ j N, s.sup (schwartzSeminormFamily ℂ E4 ℂ) (g N j - f j) ≤ e j N := fun j N =>
    Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) fun p hp =>
      Finset.single_le_sum (f := fun p => schwartzSeminormFamily ℂ E4 ℂ p (g N j - f j)) (fun _ _ => apply_nonneg _ _) hp
  let B : Fin k → ℕ → ℝ := fun j N => s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + e j N
  have hB : ∀ S j N, s.sup (schwartzSeminormFamily ℂ E4 ℂ) (F S N j) ≤ B j N := fun S j N => by
    have h0 : 0 ≤ e j N := (apply_nonneg _ _).trans (hsup j N)
    simp only [F, B]
    split
    · have := map_add_le_add (s.sup (schwartzSeminormFamily ℂ E4 ℂ)) (f j) (g N j - f j)
      rw [add_sub_cancel] at this
      linarith [hsup j N]
    · linarith
  have main : ∀ S : Finset (Fin k), Tendsto (fun N => Λ i N k V (F S N) - Λ i N k V f) atTop (𝓝 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [F]
    | insert a S ha ih =>
      have step : Tendsto (fun N => Λ i N k V (F (insert a S) N) - Λ i N k V (F S N)) atTop (𝓝 0) := by
        have lim : Tendsto (fun N => C * ∏ j, if j = a then e a N else B j N) atTop (𝓝 0) := by
          have : Tendsto (fun N => ∏ j, if j = a then e a N else B j N) atTop
              (𝓝 (∏ j, if j = a then 0 else s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + 0)) := by
            refine tendsto_finset_prod _ fun j _ => ?_
            by_cases h : j = a
            · simpa [h] using he a
            · simpa only [h, if_false] using (he j).const_add _
          have z : (∏ j, if j = a then (0 : ℝ) else s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ a) (if_pos rfl)
          rw [z] at this
          simpa using this.const_mul C
        refine squeeze_zero_norm' ?_ lim
        filter_upwards [hb, hg] with N hb hg
        have e1 : F S N = update (F (insert a S) N) a (f a) := by
          funext j
          by_cases h : j = a
          · subst h; simp [F, ha]
          · simp [F, update_of_ne h, h]
        rw [e1, hM.subR]
        have e2 : F (insert a S) N a = g N a := by simp [F]
        rw [e2]
        refine (hb _ fun j => ?_).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun j _ => apply_nonneg _ _) fun j _ => ?_) hC)
        · by_cases h : j = a
          · subst h; rw [update_self]; exact (within (K j)).sub_mem (hg j) (hf j)
          · rw [update_of_ne h]; simp only [F]; split
            · exact hg j
            · exact hf j
        · by_cases h : j = a
          · subst h; rw [update_self, if_pos rfl]; exact hsup j N
          · rw [update_of_ne h, if_neg h]; exact hB _ j N
      simpa using step.add ih
  have := main Finset.univ
  simpa [F] using this

/-- **Invariance under the mesh gives invariance under all translations in the limit of the cutoff.** -/
theorem shift_limit {Λ : Fam} (hM : Multi Λ) {a : ℕ → ℝ} (ha : ∀ N, 0 < a N) (hl : Tendsto a atTop (𝓝 0))
    {O : Set E4} (hO : IsOpen O) {W : Set (E4 × E4)} (hW : IsOpen W)
    (hb : ∀ (k : ℕ) (V : Fin k → Label) (K : Fin k → Set E4), (∀ j, IsCompact (K j)) → (∀ j, K j ⊆ O) →
      (∀ i j, i < j → K i ×ˢ K j ⊆ W) → Bound Λ V K)
    (hinv : ∀ (k : ℕ) (V : Fin k → Label) (K : Fin k → Set E4), (∀ j, IsCompact (K j)) → (∀ j, K j ⊆ O) → ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ∀ (d : Fin 4 → ℤ) f, InBox K f → InBox K (fun j => shiftT (meshVec (a N) d) (f j)) →
        Λ i N k V (fun j => shiftT (meshVec (a N) d) (f j)) = Λ i N k V f)
    {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (v : E4) (hc : ∀ j, HasCompactSupport (f j))
    (h1 : ∀ j, tsupport (f j) ⊆ O) (h2 : ∀ j, tsupport (shiftT v (f j)) ⊆ O)
    (h3 : ∀ i j, i < j → tsupport (shiftT v (f i)) ×ˢ tsupport (shiftT v (f j)) ⊆ W) :
    ∀ᶠ i in atTop, Tendsto (fun N => Λ i N k V (fun j => shiftT v (f j)) - Λ i N k V f) atTop (𝓝 0) := by
  classical
  have cc : ∀ j, IsCompact (tsupport (shiftT v (f j))) := fun j => by
    rw [tsupport_shiftT]
    exact (Homeomorph.subRight v).isClosedEmbedding.isCompact_preimage (hc j).isCompact
  obtain ⟨s, b1, b2, b3⟩ := exists_boxes cc hO h2 hW h3
  obtain ⟨d, hd⟩ := exists_mesh ha hl v
  -- a box that contains the supports before and after
  let K' : Fin k → Set E4 := fun j => blob (s j) ∪ tsupport (f j)
  have hu : Tendsto (fun N => meshVec (a N) (d N) - v) atTop (𝓝 0) := by simpa using hd.sub_const v
  have comp : ∀ u w (g : Test), shiftT u (shiftT w g) = shiftT (u + w) g := fun u w g => by
    ext x; simp only [shiftT_apply]; congr 1; abel
  have e1 : ∀ N j, shiftT (meshVec (a N) (d N)) (f j) = shiftT (meshVec (a N) (d N) - v) (shiftT v (f j)) := fun N j => by
    rw [comp, sub_add_cancel]
  have near : ∀ᶠ N in atTop, InBox (fun j => blob (s j)) fun j => shiftT (meshVec (a N) (d N)) (f j) := by
    refine Filter.eventually_all.2 fun j => ?_
    obtain ⟨δ, hδ, hh⟩ := (cc j).exists_thickening_subset_open isOpen_interior (b1 j)
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 hu).eventually_lt_const hδ] with N hN
    rw [e1, tsupport_shiftT]
    refine fun x hx => interior_subset (hh (Metric.mem_thickening_iff.2 ⟨_, hx, ?_⟩))
    rwa [dist_eq_norm, sub_sub_cancel]
  obtain ⟨A, t, hA, hB⟩ := hb k V _ (fun j => blob_compact (s j)) b2 b3
  filter_upwards [hB, hinv k V K' (fun j => (blob_compact _).union (hc j).isCompact) fun j => Set.union_subset (b2 j) (h1 j)] with i hB hi
  obtain ⟨-, C, hC, hB⟩ := hB
  have c := close hM hC hB near (fun j => (b1 j).trans interior_subset) (fun j p => by
    simp only [e1]
    exact shift_close (cc j) hu p)
  have := c.neg
  rw [neg_zero] at this
  refine this.congr' ?_
  filter_upwards [hi, near] with N hN hn
  rw [hN (d N) f (fun j => Set.subset_union_right) (fun j => (hn j).trans Set.subset_union_left)]
  ring

end LatticeDag.Split
