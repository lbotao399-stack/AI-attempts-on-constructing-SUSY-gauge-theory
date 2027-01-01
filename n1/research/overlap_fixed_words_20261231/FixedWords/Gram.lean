import FixedWords.Stable
import LatticeDag.Split.Fields.Refl4

/-! Fixed-word comparison and Gram positivity, following Split.Fields.Refl3 and Refl4. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Split LatticeGap.Xi LatticeDag.Xi LatticeDag.FieldNodes
open scoped ComplexConjugate

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem cmp_fixed (hA : Basis R z D) {𝓥 : Finset Label} (h𝓥 : Stable D 𝓥) (k : ℕ) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ l : Word, (∀ p ∈ l, (rep hA.conventions p.1).support ⊆ 𝓥) → TW k ρ ε (l.map Prod.snd) →
      Tendsto (fun N => corrA R i N l - corrA D.R i N l) atTop (𝓝 0) := by
  obtain ⟨r, h⟩ := generating hA h𝓥 k ρ hε
  filter_upwards [h] with i ⟨hb, hd⟩ l hl hf
  set l' := l.map (unitM r) with hl'
  have key : Tendsto (fun N => corrA R i N l' - corrA D.R i N l') atTop (𝓝 0) := by
    rw [tendsto_iff_ultrafilter]
    intro 𝒰 h𝒰
    have lab : ∀ p ∈ l', (rep hA.conventions p.1).support ⊆ 𝓥 := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact hl q hq
    let 𝒢 : Set Word := {w | UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w}
    have h𝒢 : ∀ w ∈ 𝒢, GW 𝓥 k ρ ε w := fun w hw => ⟨hw.len, hw.label, hw.supp, hw.sep⟩
    have ch : ∀ gs : List Test, gs.Sublist ((l'.map fun p => (el hA.conventions p, p)).map fun p => p.2.2) → Choice 𝓥 gs ⊆ 𝒢 := by
      intro gs hg w hw
      have hg' : gs.Sublist (l'.map Prod.snd) := by simpa [Function.comp_def] using hg
      have tw : TW k ρ ε (l'.map Prod.snd) := by
        refine ⟨by simpa [hl'] using hf.len, fun f h x hx => ?_, ?_⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
          exact hf.supp _ (List.mem_map_of_mem hq) (unitM_supp r q hx)
        · have := hf.sep
          rw [List.pairwise_map] at this
          rw [hl', List.map_map, List.pairwise_map]
          exact this.imp fun {p q} hpq x hx y hy => hpq x (unitM_supp r p hx) y (unitM_supp r q hy)
      have g := (tw.sublist hg').gw hw
      refine ⟨g.len, g.label, g.supp, fun p hp => ?_, g.sep⟩
      have : p.2 ∈ l'.map Prod.snd := hg'.subset (by rw [← hw.1]; exact List.mem_map_of_mem hp)
      obtain ⟨q, hq, e⟩ := List.mem_map.1 this
      obtain ⟨q', -, rfl⟩ := List.mem_map.1 hq
      rw [← e]; exact unitM_norm r q'
    have c1 : ∀ a ∈ spanW 𝒢, Tendsto (fun N => Wv D.R D.z i N a) 𝒰 (𝓝 (L D i 𝒰 a)) := fun a ha =>
      L_lim (𝒢 := 𝒢) (fun w hw => hb w (h𝒢 w hw)) h𝒰 ha
    have c2 : ∀ a ∈ spanW 𝒢, Tendsto (fun N => Wv R z i N a) 𝒰 (𝓝 (L D i 𝒰 a)) := fun a ha =>
      lim_span (fun w hw => by
        have := ((hd w hw).mono_left h𝒰).add (c1 (mon w) (Submodule.subset_span ⟨w, hw, rfl⟩))
        simp only [Wv_mon, sub_add_cancel, zero_add] at this ⊢
        exact this) ha
    have l1 := corr_lim D.R D.z (el_rep hA.conventions D.R D.z lab) ch c1
    have l2 := corr_lim R z (el_rep hA.conventions R z lab) ch c2
    simpa [Function.comp_def] using l2.sub l1
  refine ((key.const_mul (l.map fun p => (size r p.2 : ℂ)).prod).congr fun N => ?_).trans (by simp)
  rw [corrA_unit R r i N l, corrA_unit D.R r i N l, mul_sub]

theorem gram_fixed (hA : Basis R z D) (s : Selection R) {n : ℕ} (c : Fin n → ℂ) (F : Fin n → Wd) (hF : ∀ i, Positive (F i)) :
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
  obtain ⟨r, hbd⟩ := generating hA h𝓥 (2 * k) ρ hε
  have hcmp := cmp_fixed hA h𝓥 (2 * k) ρ hε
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

end FixedWords

#print axioms FixedWords.cmp_fixed
#print axioms FixedWords.gram_fixed
