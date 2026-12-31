import TargetBroadOSCore.ActualHalfDisjoinedChainMixed432
import TargetReconstruction.Periodic.Chain
import TargetReconstruction.Periodic.ChainLinks

/-! Exact broad #2330 Chain.lean blob97f8c9cc: literal physical
chain, actual cell/size/count formula unchanged; only exterior
geometry is broadened from strict decreasing time to Disjoined. -/
namespace TargetReconstruction.Periodic.Chain.Broad
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction TargetReconstruction.Periodic TargetReconstruction.Periodic.Chain
open TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V→ℂ} {o : Ops V}

theorem sep_of_time {δ : ℝ} {x y : Space} (h : y 3+δ≤x 3) : δ≤‖x-y‖ := by
  have htime : δ≤(x-y) 3 := by rw [PiLp.sub_apply]; linarith
  exact htime.trans ((le_abs_self _).trans (by rw [←Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _))

theorem chain_sep {e : ℝ} {v : V} {g : Test} {b : Space}
    (he : 0<e) (hg : ∀ x∈tsupport g,∀ μ,|x μ-b μ|≤e/4)
    (hb : b 3=0) {u w : Word V} {δ : ℝ} (hδ : δ≤e/4)
    (huw : (u++w).Pairwise (Sep δ))
    (cross : ∀ p∈u,∀ q∈w,∀ x∈tsupport p.2,∀ y∈tsupport q.2,y 3+δ≤x 3)
    (hu : Above u) (hw : Below w) (k : ℕ) :
    (u++chain o e v g k++back (2*k*e) w).Pairwise (Sep δ) := by
  have h := List.pairwise_append.mp huw
  have s0 : ∀ p∈chain o e v g k,∀ x∈tsupport p.2,
      -(2*k*e)+3/4*e≤x 3 ∧ x 3≤ -(3/4*e) := fun p hp x hx=>by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h1 := link_time hg hb j x hx
    have h2 : (j:ℝ)+1≤k := by exact_mod_cast List.mem_range.mp hj
    have h3 : (0:ℝ)≤j := Nat.cast_nonneg j
    unfold tm at h1
    constructor <;> nlinarith
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨h.1,
    ((links_gap (o:=o) (v:=v) he hg hb k).mono (by linarith)).sep,
    fun p hp q hq x hx y hy=>?_⟩,sep_move h.2.1 _,fun p hp q hq x hx y hy=>?_⟩
  · exact sep_of_time (by linarith [hu p hp x hx,(s0 q hq y hy).2])
  · obtain ⟨r,hr,z,hz,e1⟩ := back_supp hq hy
    have h0 : (0:ℝ)≤2*k*e := by positivity
    rcases List.mem_append.mp hp with hp|hp
    · exact sep_of_time (by linarith [cross p hp r hr x hx z hz])
    · exact sep_of_time (by linarith [hw r hr z hz,(s0 p hp x hx).1])

theorem chain_disjoined {e : ℝ} {v : V} {g : Test} {b : Space}
    (he : 0<e) (hg : ∀ x∈tsupport g,∀ μ,|x μ-b μ|≤e/4)
    (hb : b 3=0) (hc : HasCompactSupport g) {u w : Word V}
    (huw : Disjoined (u++w)) (hu : Above u) (hw : Below w) (k : ℕ) :
    Disjoined (u++chain o e v g k++back (2*k*e) w) := by
  obtain ⟨r,hr,hs⟩ := actualHalfCommonMargin huw
  obtain ⟨η,hη,hcross⟩ := crossMargin huw hu hw
  let δ := min (e/4) (min r η)
  have hδ : 0<δ := lt_min (by positivity) (lt_min hr hη)
  have hsep := chain_sep (o:=o) (v:=v) he hg hb (δ:=δ) (min_le_left _ _)
    (hs.imp fun hpq x hx y hy=>((min_le_right _ _).trans (min_le_left _ _)).trans (hpq x hx y hy))
    (fun p hp q hq x hx y hy=>by
      linarith [hcross p hp q hq x hx y hy,(min_le_right (e/4) (min r η)).trans (min_le_right r η)])
    hu hw k
  refine ⟨fun p hp=>?_,hsep.imp fun hpq=>Set.disjoint_left.2 fun x hx hy=>?_⟩
  · rcases List.mem_append.mp hp with hp|hp
    · rcases List.mem_append.mp hp with hp|hp
      · exact huw.1 p (List.mem_append_left _ hp)
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
        exact link_compact hc j
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
      exact compact_shift (huw.1 r (List.mem_append_right _ hr)) _
  · exact hδ.not_ge (by simpa using hpq x hx x hy)

/-- A zero test makes every nonempty chain vanish. -/
theorem zero_chain_disjoined (s : Words.SmearedLaws W) {u w : Word V} (v : V) (e X : ℝ) (hX : 0 ≤ X)
    (ord : ∀ k : ℕ, Disjoined (u ++ chain o e v 0 k ++ back (2 * k * e) w)) :
    Grows X fun k => W (u ++ chain o e v 0 k ++ back (2 * k * e) w) := by
  refine ⟨‖W (u ++ chain o e v 0 0 ++ back (2 * (0 : ℕ) * e) w)‖, fun k => ?_⟩
  cases k with
  | zero => simp
  | succ k =>
    have hz : link o e v 0 0 = (o.star v, 0) := by
      rw [link, if_pos (by simp)]
      refine Prod.ext rfl (SchwartzMap.ext fun x => ?_)
      simp [shift_apply, mirrorT_apply]
    have h := ord (k+1)
    simp only [chain, List.range_succ_eq_map, List.map_cons, hz, List.append_assoc,
      List.cons_append] at h ⊢
    rw [val_zero_test_disjoined s h, norm_zero]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg hX _)

set_option maxHeartbeats 1000000 in
/-- Bound the chain when every outer test is supported near a point. -/
theorem chain_small_disjoined {ℓ : ℝ} (hℓ : 0 < ℓ) (s : Words.SmearedLaws W) (C : Constants V)
    (cells : ∀ κ c w, Disjoined w → InCells ℓ κ c w → ‖W w‖ ≤ C.factors κ c w)
    {m : ℕ} {e : ℝ} (hm : 0 < m) (side : ℓ = 2 * m * e) (he : 0 < e) (he1 : e ≤ 1)
    {v : V} {A : Finset V} (hv : v ∈ A) (hs : o.star v ∈ A)
    {g : Test} {b : Space} (hc : HasCompactSupport g) (hne : g ≠ 0) (hb : b 3 = 0)
    (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4)
    {u w : Word V} (huw : Disjoined (u ++ w)) (hu : Above u) (hw : Below w)
    {q : ℕ} (len : (u ++ w).length = q) {ρ : ℝ} (hρ : 0 < ρ)
    (hρe : ρ * (8 * ((q : ℝ) + 1)) = e) (small : ∀ p ∈ u ++ w, Near ρ p) :
    Grows (factor C ⟨A, e / 4⟩ * size (C.r A) g)
      fun k => W (u ++ chain o e v g k ++ back (2 * k * e) w) := by
  classical
  obtain ⟨r,hr,sep⟩ := actualHalfCommonMargin huw
  obtain ⟨η,hη,cross⟩ := crossMargin huw hu hw
  let δ := min r η
  have hδ : 0<δ := lt_min hr hη
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hside : 2 * e ≤ ℓ := by rw [side]; nlinarith
  have hq : (q + 1) * (4 * ρ) ≤ ℓ := by linarith
  have h4 : ρ ≤ e / 4 := by nlinarith
  have hε : 0 < min ρ δ := lt_min hρ hδ
  have ε4 := (min_le_left ρ δ).trans h4
  let κ₁ : Kind V := ⟨A,e / 4⟩
  let κ₂ : Kind V := ⟨((u ++ w).map Prod.fst).toFinset ∪ A, min ρ δ⟩
  let κ : Bool → Kind V := fun t => cond t κ₂ κ₁
  have ep : ∀ t, 0 < (κ t).ε ∧ (κ t).ε ≤ 1 := by
    rintro (_|_)
    · change 0 < e / 4 ∧ e / 4 ≤ 1
      constructor <;> linarith
    · exact ⟨hε, ε4.trans (by linarith)⟩
  obtain ⟨B,_,hB⟩ := exists_size (C.r κ₂.labels) ((v,g) :: (u ++ w))
  let X := factor C κ₁ * size (C.r A) g
  refine ⟨X ^ q * max 1 (factor C κ₂ * B / X) ^ (q + q * m), fun k => ?_⟩
  let t : ℝ := 2 * k * e
  obtain ⟨y, hy, place'⟩ := place len hℓ hρ (min_le_left ρ δ) hq small t (base ℓ e b)
  have hy' : ∀ μ, base ℓ e b μ ≤ y μ ∧ y μ ≤ base ℓ e b μ + e / 2 := fun μ =>
    ⟨(hy μ).1, by linarith [(hy μ).2]⟩
  let O := fun j => move (-y) (link o e v g j)
  have hcell : ∀ j, tsupport (O j).2 ⊆ Cell ℓ (e / 4) (index m j) :=
    link_cell hm side he hg hb hy'
  have norm : ∀ i r, size r (O i).2 ≤ size r g :=
    fun i r => (size_shift _ _ r).trans (link_size i r)
  have ord := chain_disjoined (o := o) (v := v) he hg hb hc huw hu hw k
  have ord' : Disjoined ((u ++ chain o e v g k ++ back (2*k*e) w).map (move (-y))) :=
    actualMoveDisjoined (-y) ord
  have sep' := sep_move (chain_sep (o := o) (v := v) he hg hb ε4
    (sep.imp fun hpq x hx y hy=>
      ((min_le_right ρ δ).trans (min_le_left r η)).trans (hpq x hx y hy))
    (fun p hp q hq x hx y hy=>by
      linarith [cross p hp q hq x hx y hy,(min_le_right ρ δ).trans (min_le_right r η)])
    hu hw k) (-y)
  have hmove : List.Forall₂ (ShiftOf (-y)) (u ++ chain o e v g k ++ back (2*k*e) w)
      ((u ++ chain o e v g k ++ back (2*k*e) w).map (move (-y))) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
      fun p _=>⟨rfl,fun x=>by simp [move,shift_apply]⟩)
  beta_reduce
  rw [←s.translation (-y) _ _ ord hmove]
  have split : (u ++ chain o e v g k ++ back (2 * k * e) w).map (move (-y)) =
      u.map (move (-y)) ++ (List.range k).map O ++ (back t w).map (move (-y)) := by
    rw [List.map_append,List.map_append,chain,List.map_map]; rfl
  rw [split] at ord' sep' ⊢
  rw [List.map_append] at place'
  have length : (u.map (move (-y)) ++ (back t w).map (move (-y))).length = q := by
    simpa [back] using len
  have key := mixed_le_disjoined hℓ C cells ep Finset.subset_union_right ε4 hm ord'
    (size_pos hne (C.r A)) (B := B) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ sep' ?_
  · rw [length] at key
    refine key.trans_eq ?_
    change X ^ (q + k) * max 1 (factor C κ₂ * B / X) ^ (q + q * m) = _ * X ^ k
    rw [pow_add]; ring
  · intro p hp
    obtain ⟨r,hr,heq,_⟩ := (place' _ hp).2
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,heq.symm⟩))
  · exact fun p hp => (place' p hp).1
  · intro p hp
    obtain ⟨r,hr,_,h⟩ := (place' _ hp).2
    exact (h _).trans (hB r (List.mem_cons_of_mem _ hr))
  · intro i
    change (link o e v g i).1 ∈ A
    unfold link
    split
    · exact hs
    · exact hv
  · exact fun i => ⟨_,hcell i⟩
  · exact fun i => norm i _
  · exact fun i => (norm i _).trans (hB (v,g) List.mem_cons_self)
  · intro i
    have ne : (tsupport (O i).2).Nonempty :=
      supp_nonempty (shift_ne (link_ne hne i) (-y))
    rw [cellOf_eq hℓ (by positivity) (hcell i) ne]
    simp [index]
  · have h := ((links_gap (o := o) (v := v) he hg hb k).shift (-y)).mono
      (show e / 4 ≤ e by linarith)
    rw [chain, List.map_map] at h
    exact h.sep

/-- The growth factor depends only on the label, the cell constants and the link test. -/
theorem broadChainNode
    (sp : SplitNode) (o : Ops V) (ℓ : ℝ) (hℓ : 0<ℓ)
    (s : Words.SmearedLaws W) (cells : Words.CellBounded ℓ W) (v : V) :
    ∃ (C₀ : ℝ) (K r : ℕ), 0 ≤ C₀ ∧
      ∀ (m : ℕ) (e : ℝ), 0 < m → ℓ = 2 * m * e → 0 < e → e ≤ 1 → ∀ (g : Test) (b : Space),
        HasCompactSupport g → b 3 = 0 →
        (∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) →
        ∀ u w, Disjoined (u ++ w) → Above u → Below w →
          Grows (C₀ / e ^ K * size r g) fun k => W (u ++ chain o e v g k ++ back (2 * k * e) w) := by
  classical
  obtain ⟨C,hC⟩ := cells
  have hC' : ∀ κ c w,Disjoined w→InCells ℓ κ c w→‖W w‖≤C.factors κ c w :=
    fun κ c w _ h=>hC κ c w h
  let A : Finset V := {v, o.star v}
  have hM := zero_lt_one.trans_le (C.one_le A)
  refine ⟨C.M A * 4 ^ C.K A, C.K A, C.r A, by positivity, ?_⟩
  intro m e hm side he he1 g b hc hb hg u w huw hu hw
  have ord := fun a d (h : Disjoined (a ++ d)) (ha : Above a) (hd : Below d) =>
    chain_disjoined (o := o) (v := v) he hg hb hc h ha hd
  by_cases hne : g = 0
  · subst g
    exact zero_chain_disjoined s v e _ (mul_nonneg (by positivity) (size_nonneg _ _)) (ord u w huw hu hw)
  have eq : C.M A * 4 ^ C.K A / e ^ C.K A = factor C ⟨A,e / 4⟩ := by
    change _ = C.M A / (e / 4) ^ C.K A
    rw [div_pow, div_div_eq_mul_div]
  rw [eq]
  let q := (u ++ w).length
  let ρ := e / (8 * ((q : ℝ) + 1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine refine_outer_disjoined s sp hρ q (chain o e v g) (fun k => 2 * k * e) ord ?_ rfl huw hu hw
  intro a d len h ha hd small
  exact chain_small_disjoined hℓ s C hC' hm side he he1 (v := v) (A := A) (by simp [A]) (by simp [A])
    hc hne hb hg h ha hd len hρ (div_mul_cancel₀ _ (by positivity)) small

end
end TargetReconstruction.Periodic.Chain.Broad
