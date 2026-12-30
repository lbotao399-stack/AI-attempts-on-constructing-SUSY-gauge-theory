import LatticeDag.Split.Fields.Refl4

/-!
# Four clauses of `ReflectionClauses`: `positive`, `real`, `null_star`, `star_star`
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit FieldNodes MeasureTheory
open scoped ComplexConjugate

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

section
variable {S : Schwinger} {G : Points} {o : Ops} (hC : Conventions D) (adj : ∀ V, D.θ 0 V - o.star V ∈ null G)
include hC adj

/-- The reflection of the notes and the adjoint of labels agree up to null fields. -/
theorem tL_star (V : Label) : tL hC V - o.star V ∈ null G := by
  have : tL hC V - o.star V = ∑ v ∈ (rep hC V).support, conj (rep hC V v) • (D.θ 0 v - o.star v) := by
    conv_lhs => rw [← rep_sum hC V, rep_sum hC V]
    conv_lhs => enter [2]; rw [← rep_sum hC V, map_sum]
    rw [tL, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [LinearMap.map_smulₛₗ, smul_sub]
  rw [this]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (adj v)

theorem star_onto (X : Label) : ∃ Y, X - o.star Y ∈ null G := by
  refine ⟨∑ v ∈ (rep hC X).support, conj (rep hC X v) • D.θ 0 v, ?_⟩
  have : X - o.star (∑ v ∈ (rep hC X).support, conj (rep hC X v) • D.θ 0 v) =
      ∑ v ∈ (rep hC X).support, rep hC X v • (D.θ 0 (D.θ 0 v) - o.star (D.θ 0 v)) := by
    conv_lhs => enter [1]; rw [← rep_sum hC X]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [LinearMap.map_smulₛₗ, smul_sub, hC.theta_theta 0 v (rep_gen hC X v hv)]; simp
  rw [this]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (adj _)

theorem refl_mod {l l' : Wd} (h : Reflected o l l') :
    List.Forall₂ (fun p q => p.1 - q.1 ∈ null G ∧ p.2 = q.2) (l.map (tM hC)).reverse l' := by
  rw [← List.reverse_reverse l', List.forall₂_reverse_iff, List.forall₂_map_left_iff]
  refine h.imp fun p q hpq => ⟨by rw [hpq.1]; exact tL_star hC adj p.1, ?_⟩
  ext x
  rw [show (tM hC p).2 = theta p.2 from reflT_eq _, theta_apply, ← hpq.2, FieldNodes.flip_flip]

end

theorem rev_ordered (hC : Conventions D) {l : Wd} (h : Ordered l) : Ordered (l.map (tM hC)).reverse := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    simp only [tM, reflT_eq]; exact theta_compact (h.1 q hq)
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine h.2.imp fun {p q} hpq x hx y hy => ?_
    simp only [tM, reflT_eq] at hx hy
    have := hpq _ (theta_supp hy) _ (theta_supp hx)
    rw [flip_zero, flip_zero] at this; linarith

/-- The word moved by `v`. -/
def mv (v : E4) (l : Wd) : Wd := l.map fun p => (p.1, shiftT v p.2)

theorem mv_ordered {l : Wd} (h : Ordered l) (v : E4) : Ordered (mv v l) := by
  have := ordered_shift (ordered_tuple h) v
  have e : mv v l = List.ofFn fun i => ((l.get i).1, shiftT v (l.get i).2) := by
    conv_lhs => rw [mv, ofFn_word l, List.map_ofFn]
    rfl
  rw [e]; exact tuple_ordered this

theorem val_mv (hA : Leaves R z D) (hT : LatticeTranslation R) (s : Selection R) {l : Wd} (h : Ordered l) (v : E4) : val s.S (mv v l) = val s.S l := by
  have e : mv v l = List.ofFn fun i => ((l.get i).1, shiftT v (l.get i).2) := by
    conv_lhs => rw [mv, ofFn_word l, List.map_ofFn]
    rfl
  rw [e, val_ofFn, schwinger_shift hA hT s _ (ordered_tuple h)]
  rfl

theorem e0_zero (t : ℝ) : (t • e0) 0 = t := by simp [e0]

theorem flip_e0 (t : ℝ) : FieldNodes.flip (t • e0) = -(t • e0) := by
  ext ν; by_cases h : ν = 0 <;> simp [FieldNodes.flip, e0, h]; ring

theorem theta_shift (t : ℝ) (f : Test) : reflT 0 (shiftT (t • e0) f) = shiftT (-(t • e0)) (reflT 0 f) := by
  ext x
  rw [reflT_eq, reflT_eq, theta_apply]
  show conj (f (FieldNodes.flip x - t • e0)) = theta f (x - -(t • e0))
  rw [theta_apply]
  congr 2
  rw [show FieldNodes.flip (x - -(t • e0)) = flipE (x - -(t • e0)) from rfl, map_sub, map_neg]
  show _ = FieldNodes.flip x - -FieldNodes.flip (t • e0)
  rw [flip_e0]; simp

theorem mv_tM (hC : Conventions D) (t : ℝ) (l : Wd) : ((mv (t • e0) l).map (tM hC)).reverse = mv (-(t • e0)) (l.map (tM hC)).reverse := by
  rw [mv, mv, List.map_reverse, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [comp_apply, tM, theta_shift]

theorem mv_positive {l : Wd} (h : Ordered l) : ∃ t : ℝ, Positive (mv (t • e0) l) := by
  obtain ⟨ρ, ε, -, h1⟩ := exists_tw h
  refine ⟨ρ + 1, mv_ordered h _, fun p hp x hx => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  have := mem_closedBall_zero_iff.1 (h1.supp _ (List.mem_map_of_mem hq) (shiftT_supp hx))
  have h2 := (PiLp.norm_apply_le (x - (ρ + 1) • e0) 0).trans this
  rw [PiLp.sub_apply, e0_zero, Real.norm_eq_abs, abs_le] at h2
  linarith

theorem val_nil (s : Selection R) {G : Points} {o : Ops} (pt : PointClauses s.S G o) : val s.S [] = 1 := pt.empty _ _

/-- Reality for words at positive times, from the positivity of a two by two matrix. -/
theorem real_pos (hA : Leaves R z D) (s : Selection R) {G : Points} {o : Ops} (pt : PointClauses s.S G o) {l : Wd} (h : Positive l) :
    val s.S (l.map (tM hA.conventions)).reverse = conj (val s.S l) := by
  have pn : Positive [] := ⟨⟨by simp, List.Pairwise.nil⟩, by simp⟩
  have g := fun c : Fin 2 → ℂ => (gram hA s c ![[], l] (fun i => by fin_cases i <;> [exact pn; exact h])).2
  have n := val_nil s pt
  have g1 := g ![1, 1]
  have g2 := g ![0, 1]
  have g3 := g ![1, Complex.I]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, List.map_nil, List.reverse_nil, List.nil_append,
    List.append_nil, n] at g1 g2 g3
  apply Complex.ext
  · simp at g3 g2 ⊢; linarith
  · simp at g1 g2 ⊢; linarith

theorem real_tM (hA : Leaves R z D) (hT : LatticeTranslation R) (s : Selection R) {G : Points} {o : Ops} (pt : PointClauses s.S G o) {l : Wd} (h : Ordered l) :
    val s.S (l.map (tM hA.conventions)).reverse = conj (val s.S l) := by
  obtain ⟨t, ht⟩ := mv_positive h
  have := real_pos hA s pt ht
  rwa [mv_tM, val_mv hA hT s (rev_ordered _ h), val_mv hA hT s h] at this

section
variable (hA : Leaves R z D) (hT : LatticeTranslation R) (s : Selection R) {G : Points} {o : Ops} (pt : PointClauses s.S G o)
  (adj : ∀ V, D.θ 0 V - o.star V ∈ null G)
include hA hT pt adj

theorem c_real (l l' : Wd) (h : Ordered l) (h' : Reflected o l l') : val s.S l' = conj (val s.S l) := by
  rw [← real_tM hA hT s pt h]
  exact (val_mod pt (rev_ordered _ h) (refl_mod hA.conventions adj h')).symm

omit hT in
theorem c_positive (n : ℕ) (c : Fin n → ℂ) (F F' : Fin n → Wd) (hF : ∀ i, Positive (F i)) (hF' : ∀ i, Reflected o (F i) (F' i)) :
    0 ≤ (form s.S c c F' F).re := by
  have := (gram hA s c F hF).1
  convert this using 2
  unfold form
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  refine (val_mod pt (tM_ordered _ (hF a) (hF b)) ?_).symm
  exact List.rel_append (refl_mod hA.conventions adj (hF' a)) (List.forall₂_same.2 fun p _ => ⟨by simp, rfl⟩)

theorem c_null_star (rot : RotationClauses G o) : ∀ V ∈ null G, o.star V ∈ null G := by
  -- one starred null label at ordered times
  have z1 : ∀ k (i : Fin k) (V : Fin k → Label) (x : Fin k → E4), (∃ W ∈ null G, V i = o.star W) → (∀ a b, a < b → x a 0 < x b 0) → G k x V = 0 := by
    rintro k i V x ⟨W, hW, e⟩ hx
    refine zero_of_ordered (g := fun x => G k x V) (pt.smooth k V).continuousOn (fun f hf => ?_) hx
    rw [← pt.kernel k V f hf]
    choose Y hY using fun j => star_onto hA.conventions adj (G := G) (V j)
    let U : Fin k → Label := fun j => if j = i then W else Y j
    have hU : ∀ j, V j - o.star (U j) ∈ null G := fun j => by
      by_cases h : j = i
      · subst h; simp [U, e]
      · simp only [U, if_neg h]; exact hY j
    rw [S_mod pt hf hU]
    -- the reflected word
    let l : Wd := List.ofFn fun j : Fin k => (U j.rev, theta (f j.rev))
    have hl : Ordered l := tuple_ordered (ordered_theta hf)
    have hr : Reflected o l (List.ofFn fun j => (o.star (U j), f j)) := by
      unfold Reflected
      rw [List.forall₂_iff_get]
      refine ⟨by simp [l], fun j h1 h2 => ?_⟩
      simp only [l, List.length_ofFn] at h1
      have h3 : k - 1 - j < k := by omega
      have e : Fin.rev ⟨j, h1⟩ = ⟨k - 1 - j, h3⟩ := by ext; simp [Fin.val_rev]; omega
      simp only [l, List.get_eq_getElem, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, e]
      exact ⟨trivial, fun x => by rw [theta_apply, Complex.conj_conj]⟩
    have := c_real hA hT s pt adj _ _ hl hr
    rw [val_ofFn, val_ofFn] at this
    rw [this, S_congr pt (V' := update (fun j => U j.rev) i.rev 0) (ordered_theta hf) fun x hx => ?_, pt.kernel _ _ _ (ordered_theta hf)]
    · simp [(G k _).map_update_zero]
    · rw [(G k x).map_update_zero]
      have : (fun j : Fin k => U j.rev) = update (fun j => U j.rev) i.rev W := by
        funext j; by_cases h : j = i.rev
        · subst h; simp [U]
        · simp [h]
      rw [this]; exact hW k _ _ x hx
  -- all points
  have : (null G ⊔ (Submodule.map o.star (null G))) ≤ null G := by
    refine null_of_ordered pt _ (fun V hV => ?_) fun k i V x hV hx => ?_
    · obtain ⟨a, ha, b, ⟨W, hW, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hV
      rw [map_add]
      refine add_mem (Submodule.mem_sup_left (rot.null_rot _ a ha)) ?_
      have := rot.star_rot (-1) (-1) (-1) (-1) (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by ext i j; fin_cases i <;> fin_cases j <;> simp) W
      have e : o.par (o.star W) = o.star (o.par W) - (o.star (o.rot (-1, -1) W) - o.rot (-1, -1) (o.star W)) := by simp [Ops.par]
      rw [e]
      exact sub_mem (Submodule.mem_sup_right ⟨_, rot.null_rot _ W hW, rfl⟩) (Submodule.mem_sup_left this)
    · have inj : Injective x := fun a b e => by
        rcases lt_trichotomy a b with l | l | l
        · have := hx a b l; rw [e] at this; exact (lt_irrefl _ this).elim
        · exact l
        · have := hx b a l; rw [e] at this; exact (lt_irrefl _ this).elim
      obtain ⟨a, ha, b, ⟨W, hW, rfl⟩, e⟩ := Submodule.mem_sup.1 hV
      have e2 : V = update V i (a + o.star W) := by rw [e, update_eq_self]
      rw [e2, (G k x).map_update_add, ha k i V x inj, zero_add]
      exact z1 k i _ x ⟨W, hW, by simp⟩ hx
  exact fun V hV => this (Submodule.mem_sup_right ⟨V, hV, rfl⟩)

theorem c_star_star (rot : RotationClauses G o) (V : Label) : o.star (o.star V) - V ∈ null G := by
  have ns := c_null_star hA hT s pt adj rot
  let M : Submodule ℂ Label := Submodule.comap ((o.star.comp o.star : Label →ₗ[ℂ] Label) - LinearMap.id) (null G)
  have : (⊤ : Submodule ℂ Label) ≤ M := by
    rw [← hA.conventions.span, Submodule.span_le]
    intro v hv
    show o.star (o.star v) - v ∈ null G
    have h1 := ns _ (adj v)
    have h2 := adj (D.θ 0 v)
    rw [hA.conventions.theta_theta 0 v hv] at h2
    rw [map_sub] at h1
    have := neg_mem (add_mem h1 h2)
    convert this using 1; abel
  exact this (Submodule.mem_top : V ∈ ⊤)

end

end LatticeDag.Split
