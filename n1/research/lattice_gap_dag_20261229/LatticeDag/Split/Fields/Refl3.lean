import LatticeDag.Split.Fields.Refl2
import LatticeDag.FreeLevel
import LatticeDag.Chessboard

/-!
# Reflection positivity of the limit
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit FieldNodes
open scoped ComplexConjugate

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

/-! ## The fields of `R` and those of the notes have the same limits -/

theorem cmp (hA : Leaves R z D) {𝓥 : Finset Label} (h𝓥 : Stable D 𝓥) (k : ℕ) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ l : Word, (∀ p ∈ l, (rep hA.conventions p.1).support ⊆ 𝓥) → TW k ρ ε (l.map Prod.snd) →
      Tendsto (fun N => corrA R i N l - corrA D.R i N l) atTop (𝓝 0) := by
  obtain ⟨r, h⟩ := gw_bdd hA h𝓥 k ρ hε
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

/-! ## Words and tuples -/

theorem val_ofFn (S : Schwinger) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) : val S (List.ofFn fun i => (V i, f i)) = S k V f := by
  have key : ∀ (l : Wd) (n : ℕ) (e : l.length = n) (V : Fin n → Label) (f : Fin n → Test),
      (∀ i : Fin l.length, l.get i = (V (i.cast e), f (i.cast e))) → val S l = S n V f := by
    rintro l n rfl V f e
    unfold val
    congr 1 <;> funext i <;> rw [e] <;> rfl
  exact key _ k (by simp) V f fun i => by simp; exact ⟨rfl, rfl⟩

theorem ofFn_word (l : Wd) : l = List.ofFn fun i => ((l.get i).1, (l.get i).2) := (List.ofFn_get l).symm

theorem ordered_tuple {l : Wd} (h : Ordered l) : TimeOrdered fun i => (l.get i).2 :=
  ⟨fun i => h.1 _ (l.get_mem i), fun i j hij => List.pairwise_iff_get.1 h.2 i j hij⟩

theorem tuple_ordered {k : ℕ} {V : Fin k → Label} {f : Fin k → Test} (h : TimeOrdered f) : Ordered (List.ofFn fun i => (V i, f i)) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hp; exact h.1 i
  · rw [List.pairwise_ofFn]; exact fun i j l => h.2 i j l

theorem iter_val (s : Selection R) {l : Wd} (h : Ordered l) : IterLim (fun i N => corrA R (s.p i) (s.c N) l) (val s.S l) := by
  have := iterLim_S s (fun i => (l.get i).1) (ordered_tuple h)
  simp only [← corrA_ofFn, ← ofFn_word] at this
  exact this

theorem point_mod {G : Points} {k : ℕ} {x : Fin k → E4} (hx : Injective x) {V V' : Fin k → Label} (h : ∀ j, V j - V' j ∈ null G) : G k x V = G k x V' := by
  classical
  have key (s : Finset (Fin k)) : G k x (fun i => if i ∈ s then V i else V' i) = G k x V' := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [← ih]
      set U : Fin k → Label := fun i => if i ∈ s then V i else V' i with hU
      have e1 : (fun i => if i ∈ insert a s then V i else V' i) = update U a (V a) := by
        funext i
        by_cases e : i = a
        · subst e; simp
        · simp [hU, e]
      have e2 : U = update U a (V' a) := by
        funext i
        by_cases e : i = a
        · subst e; simp [hU, ha]
        · simp [e]
      have := h a k a U x hx
      rw [(G k x).map_update_sub, sub_eq_zero] at this
      rw [e1, this, ← e2]
  simpa using key Finset.univ

theorem S_mod {S : Schwinger} {G : Points} {o : Ops} (h : PointClauses S G o) {k : ℕ} {V V' : Fin k → Label} {f : Fin k → Test} (hf : TimeOrdered f)
    (e : ∀ j, V j - V' j ∈ null G) : S k V f = S k V' f := S_congr h hf fun _ hx => point_mod hx e

theorem val_mod {S : Schwinger} {G : Points} {o : Ops} (h : PointClauses S G o) {l l' : Wd} (hl : Ordered l)
    (e : List.Forall₂ (fun p q => p.1 - q.1 ∈ null G ∧ p.2 = q.2) l l') : val S l = val S l' := by
  obtain ⟨n, e⟩ := List.forall₂_iff_get.1 e
  have e2 : l' = List.ofFn fun i : Fin l.length => ((l'.get (i.cast n)).1, (l.get i).2) := by
    refine List.ext_get (by simp [n]) fun i h1 h2 => ?_
    have := (e i (n ▸ h1) h1).2
    simp only [List.get_eq_getElem] at this
    simp [this]
  conv_lhs => rw [ofFn_word l]
  rw [e2, val_ofFn, val_ofFn]
  exact S_mod h (ordered_tuple hl) fun j => (e j j.2 (n ▸ j.2)).1

/-! ## Margins -/

theorem Half.mono {k k' : ℕ} {ρ ρ' ε ε' : ℝ} {fs : List Test} (h : Half k ρ ε fs) (hk : k ≤ k') (hρ : ρ ≤ ρ') (hε : ε' ≤ ε) : Half k' ρ' ε' fs :=
  ⟨⟨h.tw.len.trans hk, fun f hf => (h.tw.supp f hf).trans (Metric.closedBall_subset_closedBall hρ),
    h.tw.sep.imp fun {_ _} h x hx y hy => hε.trans (h x hx y hy)⟩, fun f hf x hx => hε.trans (h.pos f hf x hx)⟩

theorem exists_small {ι : Type*} [Finite ι] (e : ι → ℝ) (h : ∀ i, 0 < e i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ e i := by
  have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ε ≤ e i := eventually_all.2 fun i => nhdsWithin_le_nhds (eventually_le_nhds (h i))
  obtain ⟨ε, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

theorem exists_large {ι : Type*} [Finite ι] (e : ι → ℝ) : ∃ ρ : ℝ, ∀ i, e i ≤ ρ := by
  obtain ⟨ρ, h⟩ := (Set.finite_range e).bddAbove; exact ⟨ρ, fun i => h ⟨i, rfl⟩⟩

theorem exists_tw {l : Wd} (h : Ordered l) : ∃ ρ ε : ℝ, 0 < ε ∧ TW l.length ρ ε (l.map Prod.snd) := by
  obtain ⟨ρ, ε, hε, h1, h2⟩ := margin (ordered_tuple h)
  refine ⟨ρ, ε, hε, by simp, fun f hf => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    exact h1 i
  · rw [List.pairwise_map, List.pairwise_iff_get]
    intro i j hij x hx y hy
    have := h2 i j hij x hx y hy
    refine le_trans ?_ (PiLp.norm_apply_le (x - y) 0)
    rw [PiLp.sub_apply, Real.norm_eq_abs, le_abs]; right; linarith

theorem exists_half {l : Wd} (h : Positive l) : ∃ ρ ε : ℝ, 0 < ε ∧ Half l.length ρ ε (l.map Prod.snd) := by
  obtain ⟨ρ, ε, hε, h1⟩ := exists_tw h.1
  have : ∀ i : Fin l.length, ∃ e : ℝ, 0 < e ∧ ∀ x ∈ tsupport (l.get i).2, e ≤ x 0 := fun i => by
    rcases (tsupport (l.get i).2).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun x hx => by rw [h0] at hx; exact hx.elim⟩
    · obtain ⟨y, hy, hm⟩ := (h.1.1 _ (l.get_mem i)).isCompact.exists_isMinOn h0 (f := fun x : E4 => x 0) (by fun_prop)
      exact ⟨y 0, h.2 _ (l.get_mem i) y hy, fun x hx => hm hx⟩
  choose e he h2 using this
  obtain ⟨ε', hε', h3⟩ := exists_small e he
  refine ⟨ρ, min ε ε', lt_min hε hε', ⟨h1.len, h1.supp, h1.sep.imp fun {_ _} h x hx y hy => (min_le_left _ _).trans (h x hx y hy)⟩, fun f hf x hx => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
  obtain ⟨i, rfl⟩ := List.get_of_mem hp
  exact ((min_le_right _ _).trans (h3 i)).trans (h2 i x hx)

end LatticeDag.Split
