import LatticeDag.Ordered.Large

/-!
# The words of A at the residual mass and at mass zero

`MassComparison` compares words with the scalars `z` and `D.z` subtracted; `MassZero` compares words with the exact mean values subtracted. The second
follows from the first: expand each factor around its mean value, as in `near_mean`.
-/

open Filter Topology GoT Function MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 LatticeDag.BoundsSplit LatticeDag.Compact
noncomputable section
namespace LatticeDag.Ordered

variable {tr : Trajectory}

/-- `center_close` for two different masses. -/
theorem center_close2 {n : ℕ → ℕ} [∀ N, NeZero (n N)] {β m m0 : ℕ → ℝ} {A B : ∀ N, Mark → Config (n N) → Obs (n N)}
    (hA : ∀ N p, A N p ∈ Good (n N)) (hB : ∀ N p, B N p ∈ Good (n N)) (e e' : ℕ → Mark → ℂ) : ∀ l u : Word,
    (∀ s, s.Sublist l → Close (fun N => expect (β N) (m N) ((u ++ s).map (A N)).prod) fun N => expect (β N) (m0 N) ((u ++ s).map (B N)).prod) →
    (∀ p ∈ l, Close (fun N => e N p) fun N => e' N p) →
    Close (fun N => expect (β N) (m N) ((u.map (A N)).prod * (l.map fun p => A N p - e N p • (1 : Config (n N) → Obs (n N))).prod))
      fun N => expect (β N) (m0 N) ((u.map (B N)).prod * (l.map fun p => B N p - e' N p • (1 : Config (n N) → Obs (n N))).prod) := by
  have step : ∀ (m : ℕ → ℝ) {A : ∀ N, Mark → Config (n N) → Obs (n N)} (_ : ∀ N p, A N p ∈ Good (n N)) (e : ℕ → Mark → ℂ) (u t : Word) (p : Mark) (N : ℕ),
      expect (β N) (m N) ((u.map (A N)).prod * ((p :: t).map fun p => A N p - e N p • (1 : Config (n N) → Obs (n N))).prod) =
      expect (β N) (m N) (((u ++ [p]).map (A N)).prod * (t.map fun p => A N p - e N p • (1 : Config (n N) → Obs (n N))).prod) -
        e N p * expect (β N) (m N) ((u.map (A N)).prod * (t.map fun p => A N p - e N p • (1 : Config (n N) → Obs (n N))).prod) := by
    intro m A hA e u t p N
    set T := (t.map fun p => A N p - e N p • (1 : Config (n N) → Obs (n N))).prod with hT
    have gT : T ∈ Good (n N) := good_list _ fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      exact (Good _).sub_mem (hA N q) ((Good _).smul_mem _ (good_const 1))
    have gu : ∀ v : Word, (v.map (A N)).prod ∈ Good (n N) := fun v => good_list _ fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact hA N q
    have e1 : (u.map (A N)).prod * ((p :: t).map fun p => A N p - e N p • (1 : Config (n N) → Obs (n N))).prod =
        ((u ++ [p]).map (A N)).prod * T - e N p • ((u.map (A N)).prod * T) := by
      rw [List.map_cons, List.prod_cons, ← hT, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc]
    rw [e1, expect_sub _ _ (good_mul (gu _) gT) (good_mul (gu _) gT)]
  intro l
  induction l with
  | nil =>
    intro u h _
    simpa using h [] (List.Sublist.refl _)
  | cons p t ih =>
    intro u h he
    have h1 := ih (u ++ [p]) (fun s hs => by simpa using h (p :: s) (hs.cons₂ p)) fun q hq => he q (by simp [hq])
    have h2 := ih u (fun s hs => h s (hs.cons p)) fun q hq => he q (by simp [hq])
    simp only [step m hA, step m0 hB]
    exact h1.sub ((he p (by simp)).mul h2)

theorem near_mean_two {R : Renormalization tr} {R' : Renormalization (massless tr)} {z z' : ℕ → ℕ → Label → Test → ℂ} {G : Set Label} (hv : ∀ i N, vac tr i N ≠ 0) (hv0 : ∀ i N, vac (massless tr) i N ≠ 0)
    (h : ∀ w : Word, (∀ p ∈ w, p.1 ∈ G) → Xi.SepA (Xi.tests w) → ∀ᶠ i in atTop, Tendsto (fun N => wordVal R z i N w - wordVal R' z' i N w) atTop (𝓝 0)) (b : WordsBounded tr G (wordVal R z)) (w : Word) (hG : ∀ p ∈ w, p.1 ∈ G)
    (hs : Xi.SepA (Xi.tests w)) : ∀ᶠ i in atTop, Close (fun N => Xi.corrA R i N w) fun N => Xi.corrA R' i N w := by
  classical
  have all : ∀ᶠ i in atTop, ∀ s ∈ w.sublists.toFinset, Close (fun N => wordVal R z i N s) fun N => wordVal R' z' i N s := by
    refine (Filter.eventually_all_finset _).2 fun s hs' => ?_
    have hw := List.mem_sublists.1 (List.mem_toFinset.1 hs')
    exact (h s (fun p hp => hG p (hw.subset hp)) (sepA_sublist hw hs)).and (b s (fun p hp => hG p (hw.subset hp)) (sepA_sublist hw hs))
  filter_upwards [all] with i all
  let A : ∀ N, Mark → Config (tr.size i N) → Obs (tr.size i N) := fun N p => R.smear i N p.1 p.2 - z i N p.1 p.2 • 1
  let S : ∀ N, Mark → Config (tr.size i N) → Obs (tr.size i N) := fun N p => R'.smear i N p.1 p.2
  have gS : ∀ N p, S N p ∈ Good (tr.size i N) := fun N p => good_smear R' i N _ _
  let B : ∀ N, Mark → Config (tr.size i N) → Obs (tr.size i N) := fun N p => S N p - z' i N p.1 p.2 • 1
  have hA : ∀ N p, A N p ∈ Good _ := fun N p =>
    (Good _).sub_mem (good_smear R i N _ _) ((Good _).smul_mem _ (good_const 1))
  have hB : ∀ N p, B N p ∈ Good (tr.size i N) := fun N p =>
    (Good (tr.size i N)).sub_mem (gS N p) ((Good _).smul_mem _ (good_const 1))
  have wA : ∀ N w, wordVal R z i N w = expect (tr.β i N) (tr.m i N) (w.map (A N)).prod := fun N w => by
    unfold wordVal; congr 1; funext U; rw [list_eval]
    simp only [wordObs, A, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]
  have wB : ∀ N w, wordVal R' z' i N w = expect (tr.β i N) ((massless tr).m i N) (w.map (B N)).prod := fun N w => by
    unfold wordVal; congr 1; funext U; rw [list_eval]
    simp only [wordObs, B, S, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]
  have sub : ∀ s : Word, s.Sublist w → Close (fun N => wordVal R z i N s) fun N => wordVal R' z' i N s := fun s hw =>
    all s (List.mem_toFinset.2 (List.mem_sublists.2 hw))
  let e : ℕ → Mark → ℂ := fun N p => wordVal R z i N [p]
  let e' : ℕ → Mark → ℂ := fun N p => wordVal R' z' i N [p]
  have key := center_close2 (β := fun N => tr.β i N) (m := fun N => tr.m i N) (m0 := fun N => (massless tr).m i N) hA hB e e' w []
    (fun s hs => by simpa only [List.nil_append, ← wA, ← wB] using sub s hs)
    (fun p hp => sub [p] (List.singleton_sublist.2 hp))
  convert key using 1
  · funext N
    unfold Xi.corrA
    congr 1
    funext U
    rw [List.map_nil, List.prod_nil, one_mul, list_eval]
    congr 2
    funext p
    have := wordVal_single R z (hv i N) p.1 p.2
    simp only [Renormalization.field, A, e, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one, this, sub_smul]
    abel
  · funext N
    unfold Xi.corrA
    congr 1
    funext U
    rw [List.map_nil, List.prod_nil, one_mul, list_eval]
    congr 2
    funext p
    have := wordVal_single R' z' (hv0 i N) p.1 p.2
    simp only [Renormalization.field, B, S, e', Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one, this, sub_smul]
    exact (sub_sub_sub_cancel_right _ _ _).symm

theorem near_of_mass {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}
    (hz : ∀ i N V (c : ℂ) f, z i N V (c • f) = c * z i N V f) (hD : ∀ i N V (c : ℂ) f, D.z i N V (c • f) = c * D.z i N V f)
    (h : MassComparison R z D) (w : Word) (hw : ∀ p ∈ w, p.1 ∈ D.G) (hs : Xi.SepA (Xi.tests w)) :
    ∀ᶠ i in atTop, Tendsto (fun N => wordVal R z i N w - wordVal D.R D.z i N w) atTop (𝓝 0) := by
  classical
  obtain ⟨δ, h0, hp⟩ := sepA_sep w hs
  obtain ⟨ρ, hρ⟩ := sepA_ball w hs
  obtain ⟨r, h⟩ := h (w.map Prod.fst).toFinset w.length ρ δ (fun V hV => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hV); exact hw p hp) h0
  let σ : Mark → ℝ := fun p => ∑ j ∈ Finset.range (r + 1), SchwartzMap.seminorm ℂ 0 j p.2
  have σ0 : ∀ p, 0 ≤ σ p := fun p => Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  let M : ℝ := 1 + (w.map σ).sum
  have M0 : 0 < M := by
    have : 0 ≤ (w.map σ).sum := List.sum_nonneg fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact σ0 q
    simp only [M]; linarith
  set c : ℂ := ((M⁻¹ : ℝ) : ℂ) with hc
  have c0 : c ≠ 0 := by simp [hc, M0.ne']
  have sup : ∀ f : Test, tsupport (c • f : Test) ⊆ tsupport f := fun f => closure_mono (Function.support_const_smul_subset c f)
  have u : UnitWord (w.map Prod.fst).toFinset w.length r δ (Metric.closedBall 0 ρ) (w.map fun p => (p.1, c • p.2)) := by
    refine ⟨by simp, fun p hp => ?_, fun p hp => ?_, fun p hp j hj => ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (sup q.2).trans (hρ q hq)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      change SchwartzMap.seminorm ℂ 0 j (c • q.2) ≤ 1
      rw [map_smul_eq_mul, hc, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 M0).le, inv_mul_le_iff₀ M0, mul_one]
      have a : SchwartzMap.seminorm ℂ 0 j q.2 ≤ σ q := Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℂ 0 j q.2)
        (fun _ _ => apply_nonneg _ _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      have b : σ q ≤ (w.map σ).sum := List.single_le_sum
        (fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact σ0 q) _ (List.mem_map_of_mem hq)
      simp only [M]; linarith
    · rw [List.pairwise_map]
      exact hp.imp fun h x hx y hy => h x (sup _ hx) y (sup _ hy)
  filter_upwards [h] with i h
  refine Metric.tendsto_nhds.2 fun η η0 => ?_
  have Mp : 0 < M ^ w.length := pow_pos M0 _
  filter_upwards [h (η / (2 * M ^ w.length)) (by positivity)] with N h
  have e := h _ u
  rw [wordVal_scale hz, show wordVal D.R D.z i N (w.map fun p => (p.1, c • p.2)) = c ^ w.length * wordVal D.R D.z i N w from
    wordVal_scale (tr := massless tr) hD i N c w, ← mul_sub, norm_mul, norm_pow, hc, Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.2 M0).le, inv_pow, inv_mul_le_iff₀ Mp] at e
  rw [dist_zero_right]
  refine e.trans_lt ?_
  rw [show M ^ w.length * (η / (2 * M ^ w.length)) = η / 2 by field_simp; ring]
  linarith

/-- **`MassZero` follows from `MassComparison`.** -/
theorem near_massZero {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (hv : ∀ i N, vac tr i N ≠ 0)
    (hv0 : ∀ i N, vac (massless tr) i N ≠ 0) (span : Submodule.span ℂ D.G = ⊤)
    (hz : ∀ i N V (c : ℂ) f, z i N V (c • f) = c * z i N V f) (hD : ∀ i N V (c : ℂ) f, D.z i N V (c • f) = c * D.z i N V f)
    (h : MassComparison R z D) (b : WordsBounded (massless tr) D.G (wordVal D.R D.z)) :
    Near tr (Xi.corrA R) (Xi.corrA D.R) := by
  intro w hs
  have ew : w = List.ofFn fun j => ((w.get j).1, (w.get j).2) := (List.ofFn_get w).symm
  have hs' : Xi.Sp fun j => (w.get j).2 := (Xi.sepA_tests w.get).1 (by rwa [List.ofFn_get])
  suffices H : ∀ V : Fin w.length → Label, ∀ᶠ i in atTop, Tendsto (fun N => Xi.corrA R i N (List.ofFn fun j => (V j, (w.get j).2)) -
      Xi.corrA D.R i N (List.ofFn fun j => (V j, (w.get j).2))) atTop (𝓝 0) by
    have := H fun j => (w.get j).1
    rwa [← ew] at this
  have o : ∀ (S : Renormalization (massless tr)) i N (V : Fin w.length → Label), Xi.corrA S i N (List.ofFn fun j => (V j, (w.get j).2)) = S.corr i N V fun j => (w.get j).2 :=
    fun S i N V => Xi.corrA_ofFn ..
  refine multi_ind _ D.G span (fun V hV => ?_) (fun V a => ?_) (fun V a x y hx hy => ?_) fun V a c x hx => ?_
  · refine (near_mean_two hv hv0 (near_of_mass hz hD h) (bounded_mass hz hD h b) _ ?_ ((Xi.sepA_tests fun j => (V j, (w.get j).2)).2 hs')).mono fun i hi => hi.1
    simpa [List.forall_mem_ofFn_iff] using hV
  · refine Eventually.of_forall fun i => ?_
    have e1 : ∀ N, R.corr i N (update V a 0) (fun j => (w.get j).2) = 0 := fun N => by
      have := corr_smul_left R i N V (fun j => (w.get j).2) a 0 0
      rwa [zero_mul, smul_zero] at this
    have e2 : ∀ N, D.R.corr i N (update V a 0) (fun j => (w.get j).2) = 0 := fun N => by
      have := corr_smul_left D.R i N V (fun j => (w.get j).2) a 0 0
      rwa [zero_mul, smul_zero] at this
    simp only [Xi.corrA_ofFn, o, e1, e2, sub_zero]; exact tendsto_const_nhds
  · filter_upwards [hx, hy] with i hx hy
    have := hx.add hy
    rw [add_zero] at this
    refine this.congr fun N => ?_
    simp only [Xi.corrA_ofFn, o, corr_add_left]; ring
  · filter_upwards [hx] with i hx
    have := hx.const_mul c
    rw [mul_zero] at this
    refine this.congr fun N => ?_
    simp only [Xi.corrA_ofFn, o, corr_smul_left]; ring

theorem massZero_of_near {P : Programme} {X : Xi.Auxiliary P} {D : Notes P.tr} (e : atZero X.R0 = D.R) (h : Near P.tr (Xi.corrA P.R) (Xi.corrA D.R)) :
    Xi.MassZero X := by
  intro s l hl
  refine (Xi.Tiny.neg (h.tiny s hl)).congr fun i N => ?_
  rw [corr0_atZero, e]
  ring

end LatticeDag.Ordered
