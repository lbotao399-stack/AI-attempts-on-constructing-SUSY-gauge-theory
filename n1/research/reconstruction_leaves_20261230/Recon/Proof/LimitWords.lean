import Recon.Proof.SmoothTools

/-! # The nodes `LimitMulti`, `LimitBdd` and `FarBdd` of `Stmt/Smooth.lean` -/

noncomputable section
open scoped Topology
open Filter Function Metric GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem ordered_union {k : ℕ} {f : Fin k → Test} {a : Fin k} {x x' w : Test} (h : TimeOrdered (update f a x)) (h' : TimeOrdered (update f a x'))
    (hs : tsupport w ⊆ tsupport x ∪ tsupport x') (hc : HasCompactSupport w) : TimeOrdered (update f a w) := by
  have o : ∀ b ≠ a, f b = update f a x b ∧ f b = update f a x' b := fun b hb => by simp [update_of_ne hb]
  refine ⟨fun j => ?_, fun i j l p hp q hq => ?_⟩
  · by_cases e : j = a
    · subst e; simpa using hc
    · rw [update_of_ne e, (o j e).1]; exact h.1 j
  · by_cases e : i = a
    · subst e
      rw [update_self] at hp
      rw [update_of_ne l.ne'] at hq
      rcases hs hp with hp | hp
      · exact h.2 i j l p (by simpa using hp) q (by rwa [update_of_ne l.ne'])
      · exact h'.2 i j l p (by simpa using hp) q (by rwa [update_of_ne l.ne'])
    · rw [update_of_ne e] at hp
      by_cases e' : j = a
      · subst e'
        rw [update_self] at hq
        rcases hs hq with hq | hq
        · exact h.2 i j l p (by rwa [update_of_ne e]) q (by simpa using hq)
        · exact h'.2 i j l p (by rwa [update_of_ne e]) q (by simpa using hq)
      · rw [update_of_ne e'] at hq
        exact h.2 i j l p (by rwa [update_of_ne e]) q (by rwa [update_of_ne e'])

theorem ordered_add {k : ℕ} {f : Fin k → Test} {a : Fin k} {x x' : Test} (h : TimeOrdered (update f a x)) (h' : TimeOrdered (update f a x')) :
    TimeOrdered (update f a (x + x')) := by
  have c := h.1 a; have c' := h'.1 a
  rw [update_self] at c c'
  refine ordered_union h h' ?_ (c.add c')
  refine closure_minimal (fun p hp => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
  by_contra n
  rw [Set.mem_union, not_or] at n
  exact hp (by change x p + x' p = 0; rw [image_eq_zero_of_nmem_tsupport n.1, image_eq_zero_of_nmem_tsupport n.2, add_zero])

theorem ordered_smul {k : ℕ} {f : Fin k → Test} {a : Fin k} {x : Test} (c : ℂ) (h : TimeOrdered (update f a x)) : TimeOrdered (update f a (c • x)) := by
  have c' := h.1 a
  rw [update_self] at c'
  have e : tsupport (c • x : Test) ⊆ tsupport x := closure_mono (support_const_smul_subset c (x : E4 → ℂ))
  exact ordered_union h h (e.trans Set.subset_union_left) (c'.of_isClosed_subset (isClosed_tsupport _) e)

theorem limitMulti : LimitMulti R := fun s k => by
  have m := multiA R
  refine ⟨fun V f a x x' h => ?_, fun V f a c x h => ?_, fun V f a x x' h h' => ?_, fun V f a c x h => ?_⟩
  · refine (iterLim_S s _ h).unique (((iterLim_S s _ h).add (iterLim_S s _ h)).congr_ev (.of_forall fun i => .of_forall fun N => ?_))
    exact (m.addL _ _ k V f a x x').symm
  · refine (iterLim_S s _ h).unique (((iterLim_S s _ h).mul_left c).congr_ev (.of_forall fun i => .of_forall fun N => ?_))
    exact (m.smulL _ _ k V f a c x).symm
  · refine (iterLim_S s _ (ordered_add h h')).unique (((iterLim_S s _ h).add (iterLim_S s _ h')).congr_ev (.of_forall fun i => .of_forall fun N => ?_))
    exact (m.addR _ _ k V f a x x').symm
  · refine (iterLim_S s _ (ordered_smul c h)).unique (((iterLim_S s _ h).mul_left c).congr_ev (.of_forall fun i => .of_forall fun N => ?_))
    exact (m.smulR _ _ k V f a c x).symm

theorem limitBdd (hA : Leaves R z D) : LimitBdd R := fun s k V y hy => by
  obtain ⟨r, hr, ho⟩ := exists_apart hy
  have dis : ∀ i j, i < j → Disjoint (closedBall (y i) r) (closedBall (y j) r) := fun i j l =>
    Set.disjoint_left.2 fun x hx hx' => lt_irrefl _ (ho i j l x hx x hx')
  obtain ⟨A, t, hA0, h⟩ := (boundA hA V (fun j => isCompact_closedBall (y j) r) dis).sub s.hp s.hc
  obtain ⟨m, hm⟩ := sup_le_sn (V := E4) t
  refine ⟨r, hr, m, A, fun f hf => ?_⟩
  obtain ⟨b, h1, h2⟩ := iterLim_S s V (hf.ordered ho)
  have le : semi t f ≤ ∏ j, sn m (f j) := Finset.prod_le_prod (fun j _ => apply_nonneg _ _) fun j _ => hm _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le hA0)
  refine le_of_tendsto h2.norm ?_
  filter_upwards [h1, h] with i hb hi
  refine le_of_forall_pos_le_add fun η hη => ?_
  exact le_of_tendsto hb.norm (hi.1 f hf η hη)

theorem farBdd (hA : Leaves R z D) (hS : SeamTranslation D) (hT : LatticeTranslation R) (mul : LimitMulti R) : FarBdd R := by
  intro s u v h
  have hm := mul s
  classical
  set a := u.length
  set b := v.length
  let f₁ : Fin a → Test := fun j => (u.get j).2
  let f₂ : Fin b → Test := fun j => (v.get j).2
  let F : ℝ → Fin (a + b) → Test := fun t => Fin.append f₁ fun j => shiftT (t • e0) (f₂ j)
  let U : (Fin (a + b) → Label) → Wd := fun V => List.ofFn fun j => (V (Fin.castAdd b j), f₁ j)
  let W : (Fin (a + b) → Label) → Wd := fun V => List.ofFn fun j => (V (Fin.natAdd a j), f₂ j)
  have e : ∀ V t, U V ++ mv (t • e0) (W V) = List.ofFn fun j => (V j, F t j) := fun V t => by
    simp only [U, W, mv, List.map_ofFn, F]
    rw [List.ofFn_add]
    congr 2
    · funext j; simp [Fin.append_left]
    · funext j; simp [Fin.append_right]
  let V₀ : Fin (a + b) → Label := Fin.append (fun j => (u.get j).1) fun j => (v.get j).1
  have eU : U V₀ = u := by
    conv_rhs => rw [ofFn_word u]
    simp only [U, V₀, Fin.append_left, f₁]; rfl
  have eW : W V₀ = v := by
    conv_rhs => rw [ofFn_word v]
    simp only [W, V₀, Fin.append_right, f₂]; rfl
  have mv0 : ∀ l : Wd, mv ((0 : ℝ) • e0) l = l := fun l => by
    unfold mv; refine (List.map_congr_left fun p _ => ?_).trans (List.map_id l)
    show (p.1, _) = p
    ext x
    · rfl
    · show p.2 (x - (0 : ℝ) • e0) = p.2 x; rw [zero_smul, sub_zero]
  have o0 : TimeOrdered (F 0) := by
    have h0 : Ordered (List.ofFn fun j => (V₀ j, F 0 j)) := by rw [← e, mv0, eU, eW]; exact h
    refine ⟨fun j => h0.1 (V₀ j, F 0 j) ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩), fun i j hij => ?_⟩
    exact (List.pairwise_ofFn.1 h0.2) hij
  have oV : ∀ V, Ordered (U V ++ W V) := fun V => by
    have := tuple_ordered (V := V) o0
    rwa [← e, mv0] at this
  have oF : ∀ t : ℝ, 0 ≤ t → TimeOrdered (F t) := fun t ht => by
    have h0 := far_ordered (oV V₀) ht
    rw [e] at h0
    refine ⟨fun j => h0.1 (V₀ j, F t j) ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩), fun i j hij => ?_⟩
    exact (List.pairwise_ofFn.1 h0.2) hij
  have key : ∀ (σ : Finset (Fin (a + b))) (V : Fin (a + b) → Label), (∀ j, j ∉ σ → V j ∈ D.G) → ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖s.S (a + b) V (F t)‖ ≤ C := by
    intro σ
    induction σ using Finset.induction_on with
    | empty =>
      intro V hV
      obtain ⟨C, hC⟩ := far_G hA hS hT s (oV V) (by
        have := e V 0
        rw [mv0] at this
        rw [this]
        intro p hp
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp
        exact hV j (by simp))
      exact ⟨C, fun t ht => by have := hC t ht; rwa [e, val_ofFn] at this⟩
    | insert i σ hi ih =>
      intro V hV
      have : ∀ X ∈ Submodule.span ℂ D.G, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖s.S (a + b) (update V i X) (F t)‖ ≤ C := by
        intro X hX
        induction hX using Submodule.span_induction with
        | mem x hx =>
          refine ih _ fun j hj => ?_
          by_cases h : j = i
          · subst h; simpa using hx
          · rw [update_of_ne h]; exact hV j (by simp [h, hj])
        | zero => exact ⟨0, fun t ht => by
            have := (hm (a + b)).smulL V (F t) i 0 0 (oF t ht)
            rw [zero_smul, zero_mul] at this; rw [this, norm_zero]⟩
        | add x y _ _ hx hy =>
          obtain ⟨C, hC⟩ := hx
          obtain ⟨C', hC'⟩ := hy
          refine ⟨C + C', fun t ht => ?_⟩
          rw [(hm (a + b)).addL V (F t) i x y (oF t ht)]
          exact (norm_add_le _ _).trans (add_le_add (hC t ht) (hC' t ht))
        | smul c x _ hx =>
          obtain ⟨C, hC⟩ := hx
          refine ⟨‖c‖ * C, fun t ht => ?_⟩
          rw [(hm (a + b)).smulL V (F t) i c x (oF t ht), norm_mul]
          exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)
      have := this (V i) (by rw [hA.conventions.span]; trivial)
      rwa [update_eq_self] at this
  obtain ⟨C, hC⟩ := key Finset.univ V₀ (by simp)
  refine ⟨C, fun t ht => ?_⟩
  have := hC t ht
  rwa [← val_ofFn s.S, ← e, eU, eW] at this

example (hA : Leaves R z D) : LimitMulti R ∧ LimitBdd R := ⟨limitMulti, limitBdd hA⟩

end Recon.Smooth
