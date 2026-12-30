import Recon.Stmt.TimeCut

/-!
# The node `GramG`

`Split.gram` (LatticeDag/Split/Fields/Refl4.lean) for labels of the generating set, with the reflection `reflW D.θ 0` of the notes.
A generating label stands for itself,
so no representation by other labels is chosen. No use of the vacuum energy or of functions at points.
-/

noncomputable section
open scoped ComplexConjugate Topology
open Filter Function GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes

namespace Recon.Smooth

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

/-- The element of one field. -/
def el1 (p : Mark) : FA := mon [p]

theorem el1_rep {tr' : Trajectory} (R' : Renormalization tr') (z' : ℕ → ℕ → Label → Test → ℂ) {𝓥 : Finset Label} {l : Word}
    (h : ∀ p ∈ l, p.1 ∈ 𝓥) :
    Split.Rep R' z' 𝓥 (l.map fun p => (el1 p, p)) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  exact ⟨Submodule.subset_span ⟨_, ⟨p.1, h p hp, rfl⟩, rfl⟩, fun i N => ⟨z' i N p.1 p.2, act_gen R' z' i N p⟩⟩

theorem dag_el1 (θ : Fin 4 → Label → Label) (p : Mark) : dag θ (el1 p) = el1 (reflM θ 0 p) := dag_gen p

theorem dag1_rep {𝓥 : Finset Label} (h𝓥 : Stable D 𝓥) {l : Word} (h : ∀ p ∈ l, p.1 ∈ 𝓥) :
    Split.Rep D.R D.z 𝓥 (l.map fun p => (dag D.θ (el1 p), reflM D.θ 0 p)) := by
  have := el1_rep D.R D.z (𝓥 := 𝓥) (l := l.map (reflM D.θ 0)) fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact h𝓥.refl 0 _ (h q hq)
  simpa [Function.comp_def, dag_el1] using this

/-- `Split.gram_lim` for generating labels. -/
theorem gram1_lim {𝓥 : Finset Label} (h𝓥 : Stable D 𝓥) {k i : ℕ} {ρ ε : ℝ} (hε : 0 < ε) (hi : RP D i) (hρ : ρ ≤ tr.side i / 2 - ε)
    (hb : ∀ w, GW 𝓥 (2 * k) ρ ε w → ∃ K, ∀ᶠ N in atTop, ‖wordVal D.R D.z i N w‖ ≤ K) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {l : Word} (hl : ∀ p ∈ l, p.1 ∈ 𝓥) (hf : Half k ρ ε (l.map Prod.snd)) :
    cent (L D i 𝒰) (l.map el1) ∈ spanW (HW 𝓥 k ρ ε) ∧
    ∀ l' : Word, (∀ p ∈ l', p.1 ∈ 𝓥) → Half k ρ ε (l'.map Prod.snd) →
    Tendsto (fun N => corrA D.R i N (reflW D.θ 0 l ++ l')) 𝒰
      (𝓝 (L D i 𝒰 (dag D.θ (cent (L D i 𝒰) (l.map el1)) * cent (L D i 𝒰) (l'.map el1)))) := by
  have sub : ∀ s : List FA, s.Sublist (l.map el1) → s.prod ∈ spanW (HW 𝓥 k ρ ε) := fun s hs => by
    refine (el1_rep D.R D.z hl).mem (fun gs hg => hf.hw (by simpa [Function.comp_def] using hg)) (by simpa [Function.comp_def] using hs)
  have pos := fun a (ha : a ∈ spanW (HW 𝓥 k ρ ε)) => pos_span h𝓥 hε hi hρ hb h𝒰 ha
  have one : (1 : FA) ∈ spanW (HW 𝓥 k ρ ε) := by simpa using sub [] (List.nil_sublist _)
  refine ⟨by simpa [cent] using cent_mem (L D i 𝒰) (l.map el1) 1 fun s hs => by simpa using sub s hs, fun l' hl' hf' => ?_⟩
  rw [dag_cent, ← cent_append]
  · have rep2 : Split.Rep D.R D.z 𝓥 ((l.map fun p => (dag D.θ (el1 p), reflM D.θ 0 p)).reverse ++ l'.map fun p => (el1 p, p)) := by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact dag1_rep h𝓥 hl q (List.mem_reverse.1 hq)
      · exact el1_rep D.R D.z hl' q hq
    have := corr_lim D.R D.z (l := L D i 𝒰) rep2 (𝒢 := {w | GW 𝓥 (2 * k) ρ ε w}) (fun gs hg w hw => ((hf.join hε hf').sublist ?_).gw hw)
      fun a ha => L_lim hb h𝒰 ha
    · simpa [List.map_reverse, Function.comp_def, reflW] using this
    · simpa [List.map_reverse, Function.comp_def, reflM] using hg
  · intro x hx
    have hx' : x ∈ spanW (HW 𝓥 k ρ ε) := by simpa using sub [x] (List.singleton_sublist.2 hx)
    simpa [dag_one] using herm pos one hx'

/-- A reflected word and a word at positive times are ordered. -/
theorem reflW_ordered (θ : Fin 4 → Label → Label) {l l' : Wd} (h : FieldNodes.Positive l) (h' : FieldNodes.Positive l') :
    Ordered (reflW θ 0 l ++ l') := by
  have sg : ∀ p ∈ reflW θ 0 l, ∃ q ∈ l, p.2 = theta q.2 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    exact ⟨q, hq, reflT_eq _⟩
  refine ⟨fun p hp => ?_, List.pairwise_append.2 ⟨?_, h'.1.2, fun p hp q hq x hx y hy => ?_⟩⟩
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, e⟩ := sg p hp
      rw [e]; exact theta_compact (h.1.1 q hq)
    · exact h'.1.1 p hp
  · unfold reflW
    rw [List.pairwise_reverse, List.pairwise_map]
    refine h.1.2.imp fun {p q} hpq x hx y hy => ?_
    simp only [reflM, reflT_eq] at hx hy
    have := hpq _ (theta_supp hy) _ (theta_supp hx)
    rw [flip_zero, flip_zero] at this; linarith
  · obtain ⟨r, hr, e⟩ := sg p hp
    rw [e] at hx
    have h1 := h.2 r hr _ (theta_supp hx)
    have h2 := h'.2 q hq y hy
    rw [flip_zero] at h1; linarith

/-- **The node `GramG`.** -/
theorem gramG (hA : Leaves R z D) : GramG R D := by
  classical
  intro s n c F hFG
  have hF := fun a => (hFG a).1
  set hC := hA.conventions
  choose ρ₁ ε₁ hε₁ h₁ using fun a => exists_half (hF a)
  obtain ⟨ρ, hρ⟩ := exists_large ρ₁
  obtain ⟨ε, hε, hε'⟩ := exists_small ε₁ hε₁
  obtain ⟨k, hk⟩ : ∃ k, ∀ a, (F a).length ≤ k :=
    ⟨Finset.univ.sup fun a => (F a).length, fun a => Finset.le_sup (f := fun a => (F a).length) (Finset.mem_univ a)⟩
  have hf : ∀ a, Half k ρ ε ((F a).map Prod.snd) := fun a => (h₁ a).mono (hk a) (hρ a) (hε' a)
  -- the labels, their reflections, and the labels which represent them in the comparison `cmp`
  let sL : List Label := (List.ofFn F).flatten.flatMap fun p => [p.1, D.θ 0 p.1]
  have memL : ∀ a, ∀ p ∈ F a, p.1 ∈ sL ∧ D.θ 0 p.1 ∈ sL := fun a p hp => by
    have : p ∈ (List.ofFn F).flatten := List.mem_flatten.2 ⟨F a, (List.mem_ofFn' _ _).2 ⟨a, rfl⟩, hp⟩
    exact ⟨List.mem_flatMap.2 ⟨p, this, by simp⟩, List.mem_flatMap.2 ⟨p, this, by simp⟩⟩
  let s1 : Finset Label := Finset.univ.biUnion fun a => ((F a).map Prod.fst).toFinset
  have mem1 : ∀ a, ∀ p ∈ F a, p.1 ∈ s1 := fun a p hp =>
    Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, List.mem_toFinset.2 (List.mem_map_of_mem hp)⟩
  obtain ⟨𝓥, h𝓥, hs⟩ := exists_stable hC (s1 ∪ sL.toFinset.biUnion fun V => (rep hC V).support) (fun v hv => by
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨a, -, h⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      exact (hFG a).2 p hp
    · obtain ⟨V, -, h⟩ := Finset.mem_biUnion.1 hv; exact rep_gen hC V v h)
  have lab : ∀ a, ∀ p ∈ F a, p.1 ∈ 𝓥 := fun a p hp => hs (Finset.mem_union_left _ (mem1 a p hp))
  have hs' : ∀ V ∈ sL, (rep hC V).support ⊆ 𝓥 := fun V hV =>
    ((Finset.subset_biUnion_of_mem (fun V => (rep hC V).support) (List.mem_toFinset.2 hV)).trans Finset.subset_union_right).trans hs
  obtain ⟨r, hbd⟩ := gw_bdd hA h𝓥 (2 * k) ρ hε
  have hcmp := cmp hA h𝓥 (2 * k) ρ hε
  have hside : ∀ᶠ i in atTop, ρ ≤ tr.side i / 2 - ε := by
    filter_upwards [tr.side_lim.eventually_ge_atTop (2 * (ρ + ε))] with i hi; linarith
  choose box hbox hlim using fun a b => iter_val s (reflW_ordered D.θ (hF a) (hF b))
  have hbox' : ∀ᶠ i in atTop, ∀ a b, Tendsto (fun N => corrA R (s.p i) (s.c N) (reflW D.θ 0 (F a) ++ F b)) atTop (𝓝 (box a b i)) :=
    eventually_all.2 fun a => eventually_all.2 fun b => hbox a b
  have key : ∀ᶠ i in atTop, 0 ≤ (∑ a, ∑ b, star (c a) * c b * box a b i).re ∧ (∑ a, ∑ b, star (c a) * c b * box a b i).im = 0 := by
    filter_upwards [hbox', s.hp.tendsto_atTop.eventually ((hbd.and hcmp).and (hside.and hA.reflection))] with i hb ⟨⟨hbd, hcmp⟩, hside, hRP⟩
    let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (map s.c atTop)
    have h1 : (𝒰 : Filter ℕ) ≤ map s.c atTop := Ultrafilter.of_le _
    have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := h1.trans s.hc.tendsto_atTop
    set l := L D (s.p i) 𝒰
    let A : Fin n → FA := fun a => cent l ((F a).map el1)
    have g := fun a => gram1_lim h𝓥 hε hRP hside hbd.1 h𝒰 (lab a) (hf a)
    have eq : ∀ a b, box a b i = l (dag D.θ (A a) * A b) := fun a b => by
      have t1 := (g a).2 (F b) (lab b) (hf b)
      have t2 := (hcmp (reflW D.θ 0 (F a) ++ F b) (fun p hp => ?_) ?_).mono_left h𝒰
      · have t3 : Tendsto (fun N => corrA R (s.p i) N (reflW D.θ 0 (F a) ++ F b)) 𝒰 (𝓝 (box a b i)) := (tendsto_map'_iff.2 (hb a b)).mono_left h1
        have t4 := t2.add t1
        simp only [sub_add_cancel, zero_add] at t4
        exact tendsto_nhds_unique t3 t4
      · rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
          exact hs' _ (memL a q hq).2
        · exact hs' _ (memL b p hp).1
      · have := (hf a).join hε (hf b)
        simpa [reflW, reflM, Function.comp_def, List.map_reverse] using this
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
      (𝓝 (∑ a, ∑ b, star (c a) * c b * val s.S (reflW D.θ 0 (F a) ++ F b))) :=
    tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun b _ => (hlim a b).const_mul _
  refine lim_nonneg T fun η hη => key.mono fun i hi => ⟨_, hi.1, ?_⟩
  have : (∑ a, ∑ b, star (c a) * c b * box a b i) = ((∑ a, ∑ b, star (c a) * c b * box a b i).re : ℂ) :=
    Complex.ext rfl (hi.2.trans (Complex.ofReal_im _).symm)
  rw [← this, sub_self, norm_zero]; exact hη.le

example (hA : Leaves R z D) : GramG R D := gramG hA

end Recon.Smooth

#print axioms Recon.Smooth.gramG
