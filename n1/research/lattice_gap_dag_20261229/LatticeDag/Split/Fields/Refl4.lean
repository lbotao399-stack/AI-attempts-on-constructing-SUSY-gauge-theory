import LatticeDag.Split.Fields.Refl3

/-!
# The clauses `positive` and `real`
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit FieldNodes
open scoped ComplexConjugate

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem flip_eq (x : E4) : BoundsSplit.flip 0 x = FieldNodes.flip x := by
  ext ν; rw [BoundsSplit.flip_apply]
  by_cases h : ν = 0
  · subst h; rw [if_pos rfl, flip_zero]
  · simp [FieldNodes.flip, e0, h]

theorem reflT_eq (f : Test) : reflT 0 f = theta f := by
  ext x; rw [theta_apply, ← flip_eq]; rfl

theorem tM_ordered (hC : Conventions D) {l l' : Wd} (h : Positive l) (h' : Positive l') : Ordered ((l.map (tM hC)).reverse ++ l') := by
  have sg : ∀ p ∈ (l.map (tM hC)).reverse, ∃ q ∈ l, p.2 = theta q.2 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    exact ⟨q, hq, reflT_eq _⟩
  refine ⟨fun p hp => ?_, List.pairwise_append.2 ⟨?_, h'.1.2, fun p hp q hq x hx y hy => ?_⟩⟩
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, e⟩ := sg p hp
      rw [e]; exact theta_compact (h.1.1 q hq)
    · exact h'.1.1 p hp
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine h.1.2.imp fun {p q} hpq x hx y hy => ?_
    simp only [tM, reflT_eq] at hx hy
    have := hpq _ (theta_supp hy) _ (theta_supp hx)
    rw [flip_zero, flip_zero] at this; linarith
  · obtain ⟨r, hr, e⟩ := sg p hp
    rw [e] at hx
    have h1 := h.2 r hr _ (theta_supp hx)
    have h2 := h'.2 q hq y hy
    rw [flip_zero] at h1; linarith

/-- **Positivity of the limit**, with the reflection of the notes. No use of the vacuum energy. -/
theorem gram (hA : Leaves R z D) (s : Selection R) {n : ℕ} (c : Fin n → ℂ) (F : Fin n → Wd) (hF : ∀ i, Positive (F i)) :
    0 ≤ (∑ a, ∑ b, star (c a) * c b * val s.S (((F a).map (tM hA.conventions)).reverse ++ F b)).re ∧
      (∑ a, ∑ b, star (c a) * c b * val s.S (((F a).map (tM hA.conventions)).reverse ++ F b)).im = 0 := by
  classical
  set hC := hA.conventions
  choose ρ₁ ε₁ hε₁ h₁ using fun a => exists_half (hF a)
  obtain ⟨ρ, hρ⟩ := exists_large ρ₁
  obtain ⟨ε, hε, hε'⟩ := exists_small ε₁ hε₁
  obtain ⟨k, hk⟩ : ∃ k, ∀ a, (F a).length ≤ k := ⟨Finset.univ.sup fun a => (F a).length, fun a => Finset.le_sup (f := fun a => (F a).length) (Finset.mem_univ a)⟩
  have hf : ∀ a, Half k ρ ε ((F a).map Prod.snd) := fun a => (h₁ a).mono (hk a) (hρ a) (hε' a)
  let sL : List Label := (List.ofFn F).flatten.flatMap fun p => [p.1, (tM hC p).1]
  have memL : ∀ a, ∀ p ∈ F a, p.1 ∈ sL ∧ (tM hC p).1 ∈ sL := fun a p hp => by
    have : p ∈ (List.ofFn F).flatten := List.mem_flatten.2 ⟨F a, (List.mem_ofFn' _ _).2 ⟨a, rfl⟩, hp⟩
    exact ⟨List.mem_flatMap.2 ⟨p, this, by simp⟩, List.mem_flatMap.2 ⟨p, this, by simp⟩⟩
  obtain ⟨𝓥, h𝓥, hs⟩ := exists_stable hC (sL.toFinset.biUnion fun V => (rep hC V).support) (fun v hv => by
    obtain ⟨V, -, h⟩ := Finset.mem_biUnion.1 hv; exact rep_gen hC V v h)
  have hs' : ∀ V ∈ sL, (rep hC V).support ⊆ 𝓥 := fun V hV =>
    (Finset.subset_biUnion_of_mem (fun V => (rep hC V).support) (List.mem_toFinset.2 hV)).trans hs
  obtain ⟨r, hbd⟩ := gw_bdd hA h𝓥 (2 * k) ρ hε
  have hcmp := cmp hA h𝓥 (2 * k) ρ hε
  have hside : ∀ᶠ i in atTop, ρ ≤ tr.side i / 2 - ε := by
    filter_upwards [tr.side_lim.eventually_ge_atTop (2 * (ρ + ε))] with i hi; linarith
  choose box hbox hlim using fun a b => iter_val s (tM_ordered hC (hF a) (hF b))
  have hbox' : ∀ᶠ i in atTop, ∀ a b, Tendsto (fun N => corrA R (s.p i) (s.c N) (((F a).map (tM hC)).reverse ++ F b)) atTop (𝓝 (box a b i)) :=
    eventually_all.2 fun a => eventually_all.2 fun b => hbox a b
  have key : ∀ᶠ i in atTop, 0 ≤ (∑ a, ∑ b, star (c a) * c b * box a b i).re ∧ (∑ a, ∑ b, star (c a) * c b * box a b i).im = 0 := by
    filter_upwards [hbox', s.hp.tendsto_atTop.eventually ((hbd.and hcmp).and (hside.and hA.reflection))] with i hb ⟨⟨hbd, hcmp⟩, hside, hRP⟩
    let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (map s.c atTop)
    have h1 : (𝒰 : Filter ℕ) ≤ map s.c atTop := Ultrafilter.of_le _
    have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := h1.trans s.hc.tendsto_atTop
    set l := L D (s.p i) 𝒰
    let A : Fin n → FA := fun a => cent l ((F a).map (el hC))
    have lab : ∀ a, ∀ p ∈ F a, (rep hC p.1).support ⊆ 𝓥 := fun a p hp => hs' _ (memL a p hp).1
    have g := fun a => gram_lim hC h𝓥 hε hRP hside hbd.1 h𝒰 (lab a) (hf a)
    have eq : ∀ a b, box a b i = l (dag D.θ (A a) * A b) := fun a b => by
      have t1 := (g a).2 (F b) (lab b) (hf b)
      have t2 := (hcmp (((F a).map (tM hC)).reverse ++ F b) (fun p hp => ?_) ?_).mono_left h𝒰
      · have t3 : Tendsto (fun N => corrA R (s.p i) N (((F a).map (tM hC)).reverse ++ F b)) 𝒰 (𝓝 (box a b i)) := (tendsto_map'_iff.2 (hb a b)).mono_left h1
        have t4 := t2.add t1
        simp only [sub_add_cancel, zero_add] at t4
        exact tendsto_nhds_unique t3 t4
      · rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
          exact hs' _ (memL a q hq).2
        · exact lab b p hp
      · have := (hf a).join hε (hf b)
        simpa [tM, Function.comp_def, List.map_reverse] using this
    have := pos_span h𝓥 hε hRP hside hbd.1 h𝒰 (a := ∑ a, c a • A a)
      (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (g a).1)
    have e : l (dag D.θ (∑ a, c a • A a) * ∑ a, c a • A a) = ∑ a, ∑ b, star (c a) * c b * box a b i := by
      rw [dag_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [dag_smul, smul_mul_smul_comm, map_smul, smul_eq_mul, eq]; rfl
    rwa [e] at this
  have T : Tendsto (fun i => ∑ a, ∑ b, star (c a) * c b * box a b i) atTop
      (𝓝 (∑ a, ∑ b, star (c a) * c b * val s.S (((F a).map (tM hC)).reverse ++ F b))) :=
    tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun b _ => (hlim a b).const_mul _
  refine lim_nonneg T fun η hη => key.mono fun i hi => ⟨_, hi.1, ?_⟩
  have : (∑ a, ∑ b, star (c a) * c b * box a b i) = ((∑ a, ∑ b, star (c a) * c b * box a b i).re : ℂ) := Complex.ext rfl (hi.2.trans (Complex.ofReal_im _).symm)
  rw [← this, sub_self, norm_zero]; exact hη.le

end LatticeDag.Split
