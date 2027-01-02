import InvariantExtend
import ShiftReadings

/-! # A single sequence with translation-invariant tempered extensions

All estimates concern fixed compact separated tests in the original
lattice law. No invariance of the Hahn–Banach representative or passage
to a limit on tests meeting collisions is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 19000
namespace Paper.Occupied
open Filter
open scoped Topology SchwartzMap
noncomputable section
variable {k : ℕ} (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : ℕ → SU2 → ℝ)
    (Z : ℕ → Matrix Field Field ℂ)
    (ha : ∀ n, 0 < a n) (hz : Tendsto a atTop (𝓝 0))
    (hn : Tendsto (fun n => ((N n).val : ℝ) * a n) atTop atTop)
    (l : Fin k → Field) (L : 𝓢(Fin k → Space,ℂ) → ℂ)
    (hL : ∀ f : 𝓢(Fin k → Space,ℂ), HasCompactSupport f →
      (∀ x ∈ tsupport f, Function.Injective x) →
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) (w n) (Z n) l f) atTop (𝓝 (L f)))

private theorem moved_test_limit (f : 𝓢(Fin k → Space,ℂ)) (hf : HasCompactSupport f)
    (hs : ∀ x ∈ tsupport f, Function.Injective x) (v : Space) {t : ℝ} (ht : 0 ≤ t)
    (r : ℕ → ℝ) (hr : ∀ n, r n ∈ Set.Icc 0 t) (hrz : Tendsto r atTop (𝓝 0))
    (hL' : ∀ g : 𝓢(Fin k → Space,ℂ), HasCompactSupport g →
      (∀ x ∈ tsupport g, Function.Injective x) →
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) (w n) (Z n) l g) atTop (𝓝 (L g))) :
    Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) (w n) (Z n) l
      (orbitTranslate (r n • (fun _ => v)) f)) atTop (𝓝 (L f)) := by
  let d := fun _ : Fin k => v
  let J (p : ℝ × (Fin k → Space)) := p.2 - p.1 • d
  let K := J '' (Set.Icc 0 t ×ˢ tsupport f)
  have hK : IsCompact K := (isCompact_Icc.prod hf).image (by unfold J; fun_prop)
  have hi : ∀ x ∈ K, Function.Injective x := by
    rintro x ⟨⟨s,y⟩,⟨_,hy⟩,rfl⟩ i j hij
    change y i - s • v = y j - s • v at hij
    exact hs y hy (by simpa using hij)
  have hF : tsupport f ⊆ K := fun x hx => ⟨(0,x),⟨⟨le_rfl,ht⟩,hx⟩,by simp [J]⟩
  let G (n : ℕ) := orbitTranslate (r n • d) f
  have hG (n : ℕ) : tsupport (G n) ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    change orbitTranslate (r n • d) f x ≠ 0 at hx
    rw [orbitTranslate_apply] at hx
    exact ⟨(r n,x + r n • d),⟨hr n,subset_tsupport _ hx⟩,by simp [J]⟩
  obtain ⟨m,C,hC,hm⟩ := lattice_window_finite_order N a β w Z l hK (fun g hg => by
    obtain ⟨M,hM⟩ := (hL' g (hK.of_isClosed_subset (isClosed_tsupport _) hg)
      (fun x hx => hi x (hg hx))).norm.bddAbove_range
    exact ⟨M,Eventually.of_forall fun n => hM (Set.mem_range_self n)⟩)
  have hv : Tendsto G atTop (𝓝 f) := by
    have h := ((orbitTranslate_continuous f).tendsto (0 : Fin k → Space))
    have h0 : orbitTranslate 0 f = f := SchwartzMap.ext fun x => by rw [orbitTranslate_apply,add_zero]
    rw [h0] at h
    exact h.comp (by simpa using hrz.smul (tendsto_const_nhds (x:=d)) :
      Tendsto (fun n => r n • d) atTop (𝓝 0))
  have hε : Tendsto (fun n => C * jetSize 0 m (G n - f)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul
      (((jetSize_continuous 0 m).tendsto (f-f)).comp (hv.sub tendsto_const_nhds))
  let R (n : ℕ) := latticeCorrelation (N:=N n) (a n) (β n) (w n) (Z n) l
  have hdiff : Tendsto (fun n => R n (G n) - R n f) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hε
    have hsub := (tsupport_sub (G n) f).trans (Set.union_subset (hG n) hF)
    have he : R n ⇑(G n-f) = R n (G n) - R n f :=
      (lattice_window_regular N a β w Z l K n).sub _ _ (hG n) hF
    rw [← he]
    exact hm _ hsub _ (apply_nonneg _ _) (fun j hj x _ => jetSize_bound _ hj x) n
  simpa only [sub_add_cancel,zero_add] using! hdiff.add (show Tendsto
    (fun n => R n f) atTop (𝓝 (L f)) from hL' f hf hs)

include ha hz hn hL in
private theorem separated_axis_nonneg (f : 𝓢(Fin k → Space,ℂ)) (hf : HasCompactSupport f)
    (hs : ∀ x ∈ tsupport f, Function.Injective x) (i : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    L (orbitTranslate (t • (fun _ => EuclideanSpace.single i 1)) f) = L f := by
  let m (n : ℕ) := ⌊t / a n⌋₊
  let r (n : ℕ) := t - (m n : ℝ) * a n
  have hm (n : ℕ) : (m n : ℝ) * a n ≤ t :=
    (le_div_iff₀ (ha n)).mp (Nat.floor_le (div_nonneg ht (ha n).le))
  have hr (n : ℕ) : r n ∈ Set.Icc 0 t :=
    ⟨sub_nonneg.mpr (hm n),sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (ha n).le)⟩
  have hrz : Tendsto r atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hr n).1) (fun n => ?_) hz
    have he : t < ((m n:ℝ) + 1)*a n :=
      (div_lt_iff₀ (ha n)).mp (Nat.lt_floor_add_one _)
    unfold r
    linarith
  let e := EuclideanSpace.single i (1:ℝ)
  obtain ⟨hc',hs'⟩ := separated_translate f hf hs (t • e)
  have he := moved_test_limit N a β w Z l L f hf hs e ht r hr hrz hL
  have hc : Continuous (fun y : Fin k → Space => fun j => y j i) := by fun_prop
  obtain ⟨C,hC⟩ := hf.exists_bound_of_continuousOn hc.continuousOn
  have hb : ∀ y, f y ≠ 0 → ∀ j, |y j i| ≤ C :=
    fun y hy j => (norm_le_pi_norm (fun m => y m i) j).trans (hC y (subset_tsupport f hy))
  refine tendsto_nhds_unique (hL _ hc' hs') (he.congr' ?_)
  filter_upwards [hz.eventually (gt_mem_nhds zero_lt_one),
    hn.eventually (eventually_gt_atTop (2*(C+t+1)))] with n hu hv
  have hR : C + t + a n < ((N n).val:ℝ) * a n / 2 := by linarith
  simp only [show ∀ z, ⇑(orbitTranslate z f) = fun x => f (x+z) from
    fun z => funext (orbitTranslate_apply z f)]
  exact (Reflection.latticeCorrelation_steps (a n) (β n) (w n) (Z n) l i f
    (ha n) hR hb (m n) (hm n)).symm

include ha hz hn hL in
/-- Compact separated probes can include equal times at distinct points. -/
theorem separated_limit_axis (f : 𝓢(Fin k → Space,ℂ)) (hf : HasCompactSupport f)
    (hs : ∀ x ∈ tsupport f, Function.Injective x) (i : Fin 4) (t : ℝ) :
    L (orbitTranslate (t • (fun _ => EuclideanSpace.single i 1)) f) = L f := by
  rcases le_total 0 t with ht | ht
  · exact separated_axis_nonneg N a β w Z ha hz hn l L hL f hf hs i ht
  obtain ⟨hc',hs'⟩ := separated_translate f hf hs (t • EuclideanSpace.single i 1)
  have h := separated_axis_nonneg N a β w Z ha hz hn l L hL _ hc' hs' i (neg_nonneg.mpr ht)
  rw [orbitTranslate_comp,neg_smul,show -(t • (fun _ : Fin k => EuclideanSpace.single i (1:ℝ))) +
      (fun _ => t • EuclideanSpace.single i 1) = 0 from neg_add_cancel _] at h
  rw [show orbitTranslate 0 f = f from SchwartzMap.ext fun x => by
    rw [orbitTranslate_apply,add_zero]] at h
  exact h.symm

include ha hz hn in
/-- On the same physical sequence and the same power bound as
lattice_tempered_direct, the extensions can be taken exactly invariant
under all spacetime translations on all joint Schwartz tests. -/
theorem lattice_tempered_invariant
    (m b : (k : ℕ) → (Fin k → Field) → ℕ)
    (hp : ∀ k (l : Fin k → Field), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      ∀ f : 𝓢(Fin k → Space,ℂ),
        (∀ x ∈ tsupport f, ‖x‖ ≤ 2*t ∧ ∀ i j, i ≠ j → 1 ≤ t * ‖x i - x j‖) →
        ∀ᶠ n in atTop, ‖latticeCorrelation (N:=N n) (a n) (β n) (w n) (Z n) l f‖ ≤
          C * t^(b k l) * jetSize 0 (m k l) f) :
    ∃ (ψ : ℕ → ℕ) (T : (k : ℕ) → (Fin k → Field) → 𝓢(Fin k → Space,ℂ) →L[ℂ] ℂ),
      StrictMono ψ ∧ (∀ k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)),
        HasCompactSupport f → (∀ x ∈ tsupport f, Function.Injective x) →
        Tendsto (fun j => latticeCorrelation (N:=N (ψ j)) (a (ψ j)) (β (ψ j))
          (w (ψ j)) (Z (ψ j)) l f) atTop (𝓝 (T k l f))) ∧
      (∀ k (l : Fin k → Field), ∃ M : ℝ, 0 ≤ M ∧ ∀ f,
        ‖T k l f‖ ≤ M * jetSize (m k l + (b k l + 1) + 8) (m k l + (b k l + 1)) f) ∧
      ∀ k (l : Fin k → Field) (v : Space) f,
        T k l (orbitTranslate (fun _ => v) f) = T k l f := by
  obtain ⟨ψ,T,hψ,ht,hb⟩ := lattice_tempered_direct N a β w Z m b hp
  choose C hC hbound using hb
  choose U D hD hu he hinv using fun k l =>
    invariant_extension (T k l) (hC k l) (hbound k l)
      (separated_limit_axis (N ∘ ψ) (a ∘ ψ) (β ∘ ψ) (w ∘ ψ) (Z ∘ ψ)
        (fun i => ha (ψ i)) (hz.comp hψ.tendsto_atTop) (hn.comp hψ.tendsto_atTop)
        l (T k l) (ht k l))
  refine ⟨ψ,U,hψ,?_,fun k l => ⟨D k l,hD k l,hu k l⟩,hinv⟩
  intro k l f hf hs
  rw [he k l f hf hs]
  exact ht k l f hf hs

end
end Paper.Occupied
