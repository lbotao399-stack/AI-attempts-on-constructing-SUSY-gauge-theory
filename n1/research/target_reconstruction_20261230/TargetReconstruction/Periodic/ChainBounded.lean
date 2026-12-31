import TargetReconstruction.Periodic.ChainRefine

/-! # Boundedness under translations into the past -/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

namespace Chain
variable {V : Type}

theorem prod_count {f : V × Test → ℝ} {X Q : ℝ} (hX : 0 ≤ X) (hQ : 1 ≤ Q) (t : V × Test → Bool) : ∀ w : Word V, (∀ p ∈ w, 0 ≤ f p) →
    (∀ p ∈ w, f p ≤ if t p then X * Q else X) → (w.map f).prod ≤ X ^ w.length * Q ^ w.countP t := by
  intro w
  induction w with
  | nil => intro _ _; simp
  | cons p w ih =>
    intro h0 h1
    have a := ih (fun q hq => h0 q (List.mem_cons_of_mem _ hq)) fun q hq => h1 q (List.mem_cons_of_mem _ hq)
    have b := h1 p List.mem_cons_self
    have hf : 0 ≤ (w.map f).prod := prod_nonneg' fun q hq => h0 q (List.mem_cons_of_mem _ hq)
    have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
    rw [List.map_cons, List.prod_cons, List.length_cons, List.countP_cons]
    refine (mul_le_mul b a hf ?_).trans_eq ?_
    · split <;> positivity
    · split <;> simp only [add_zero, pow_succ] <;> ring

theorem back_gap {δ t : ℝ} {u v : Word V} (h : Gap δ (u ++ v)) (ht : 0 ≤ t) :
    Gap δ (u ++ back t v) := by
  have h' := List.pairwise_append.mp h
  refine List.pairwise_append.mpr ⟨h'.1, Gap.shift h'.2.1 (-t • e₃), fun p hp q hq x hx y hy => ?_⟩
  obtain ⟨r,hr,z,hz,hyz⟩ := back_supp hq hy
  linarith [h'.2.2 p hp r hr x hx z hz]

theorem back_dec {t : ℝ} {u v : Word V} (h : Decreasing (u ++ v)) (ht : 0 ≤ t) :
    Decreasing (u ++ back t v) := by
  obtain ⟨δ,hδ,hg⟩ := exists_gap h
  refine (back_gap hg ht).ordered hδ fun p hp => ?_
  rcases List.mem_append.mp hp with hp | hp
  · exact h.1 _ (List.mem_append_left _ hp)
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact compact_shift (h.1 _ (List.mem_append_right _ hq)) _

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

/-- The reflected past and the past are in decreasing order. -/
theorem join {w u v : Word V} (hw : Past w) (hv : Past v) (hu : Reflected o w u) :
    Decreasing (u ++ v) ∧ Above u := by
  let R : V × Test → V × Test := fun p => (o.star p.1, mirrorT 3 p.2)
  have eq : u.reverse = w.map R := by
    unfold Reflected at hu
    clear hw
    generalize u.reverse = l at hu ⊢
    induction hu with
    | nil => rfl
    | @cons p q _ _ h _ ih =>
      rw [List.map_cons, ih]
      refine congrArg (fun z => z :: _) (Prod.ext h.1 (SchwartzMap.ext fun x => ?_))
      have := h.2 (mirror 3 x)
      rw [flip_eq_mirror, mirror_twice] at this
      exact this
  have eq' : u = (w.map R).reverse := by rw [← eq, List.reverse_reverse]
  rw [eq']
  have above : Above (w.map R).reverse := by
    intro p hp x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
    have := hw.2 q hq _ (mirrorT_supp hx)
    rwa [mirror_apply, if_pos rfl, neg_lt_zero] at this
  refine ⟨⟨fun p hp => ?_, List.pairwise_append.mpr ⟨?_,hv.1.2,
    fun p hp q hq x hx y hy => (hv.2 q hq y hy).trans (above p hp x hx)⟩⟩, above⟩
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
      exact compact_refl (hw.1.1 _ hq) _
    · exact hv.1.1 _ hp
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine hw.1.2.imp fun {p q} hpq x hx y hy => ?_
    have := hpq _ (mirrorT_supp hy) _ (mirrorT_supp hx)
    rwa [mirror_apply, if_pos rfl, mirror_apply, if_pos rfl, neg_lt_neg_iff] at this

/-- For small supports, take a single kind in every cell. -/
theorem bounded_small {ℓ ρ : ℝ} (hℓ : 0 < ℓ) (s : ValueLaws o G) (cells : CellBoundLimit ℓ G)
    {u v : Word V} (h : Decreasing (u ++ v)) {q : ℕ} (len : (u ++ v).length = q)
    (hρ : 0 < ρ) (hq : (q + 1) * (4 * ρ) ≤ ℓ) (small : ∀ p ∈ u ++ v, Near ρ p) :
    ∃ B : ℝ, ∀ t ≥ 0, ‖value G (u ++ back t v)‖ ≤ B := by
  classical
  obtain ⟨C,hC⟩ := cells
  obtain ⟨δ,hδ,gap⟩ := exists_gap h
  let κ : Kind V := ⟨((u ++ v).map Prod.fst).toFinset, min ρ (min δ 1)⟩
  have hε : 0 < κ.ε := lt_min hρ (lt_min hδ one_pos)
  have hA := factor_pos C hε
  obtain ⟨B,hB,H⟩ := exists_size (C.r κ.labels) (u ++ v)
  refine ⟨(factor C κ * B)^q, fun t ht => ?_⟩
  obtain ⟨y,_,hy⟩ := place len hℓ hρ (show κ.ε ≤ ρ from min_le_left _ _) hq small t 0
  let c : V × Test → Fin 4 → ℤ := fun p => cellOf ℓ (tsupport p.2)
  have ord := back_dec h ht
  rw [← val_move s ord (-y)]
  have gap' := ((back_gap gap ht).shift (-y)).mono (show κ.ε ≤ δ from
    (min_le_right _ _).trans (min_le_left _ _))
  refine (hC (fun _ => κ) c _ (decreasing_move ord (-y)) ⟨?_,?_,?_,?_⟩).trans ?_
  · intro p hp
    obtain ⟨r,hr,he,_⟩ := (hy _ hp).2
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,he.symm⟩)
  · exact fun _ _ => ⟨hε,(min_le_right _ _).trans (min_le_right _ _)⟩
  · exact fun _ hp => sub_cellOf hℓ hε (hy _ hp).1
  · refine gap'.sep.imp ?_
    intro p q hpq _
    exact hpq
  · let f : V × Test → ℝ := fun p => factor C κ * size (C.r κ.labels) p.2
    have key := prod_count (f := f) (mul_pos hA hB).le (le_refl (1 : ℝ)) (fun _ => false)
      ((u ++ back t v).map (move (-y))) (fun _ _ => mul_nonneg hA.le (size_nonneg _ _))
      fun p hp => by
        obtain ⟨r,hr,_,hs⟩ := (hy _ hp).2
        exact mul_le_mul_of_nonneg_left ((hs _).trans (H r hr)) hA.le
    refine key.trans_eq ?_
    rw [one_pow, mul_one, List.length_map, List.length_append, back, List.length_map, ← List.length_append, len]

end Chain

open Chain in
/-- Boundedness of the matrix elements of translations. -/
theorem boundedNode : BoundedNode := by
  intro sp V _ _ o G ℓ hℓ s cells w v hw hv u hu
  obtain ⟨dec,above⟩ := join hw hv hu
  let q := (u ++ v).length
  let ρ := ℓ / (4 * ((q : ℝ) + 1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hq : (q + 1) * (4 * ρ) ≤ ℓ := by
    have h : ρ * (4 * ((q : ℝ) + 1)) = ℓ := div_mul_cancel₀ _ (by positivity)
    linarith
  have key := refine_outer s sp hρ q (I := Set.Ici (0 : ℝ)) (X := fun _ => 1)
    (fun _ => []) (fun t => t.val)
    (fun _ _ h _ _ t => by simpa using back_dec h t.property)
    (fun a b len h _ _ small => by
      obtain ⟨B,hB⟩ := bounded_small hℓ s cells h len hρ hq small
      exact ⟨B,fun t => by simpa using hB t t.property⟩)
    (u := u) (v := v) rfl dec above hv.2
  obtain ⟨B,hB⟩ := key
  exact ⟨B,fun t ht => by simpa using hB ⟨t,ht⟩⟩

end
end TargetReconstruction.Periodic
