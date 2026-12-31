import FixedWords.Gram
import FixedWords.Translations
import LatticeDag.Split.Fields.Refl5

/-! Translation and the reflected adjoint on the actual ordered limits, following Refl5. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Split LatticeGap.Xi LatticeDag.Xi LatticeDag.FieldNodes
open scoped ComplexConjugate

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem val_move (hA : Basis R z D) (hT : LatticeTranslation R) (s : Selection R) {l : Wd} (h : Ordered l) (v : E4) : val s.S (mv v l) = val s.S l := by
  have e : mv v l = List.ofFn fun i => ((l.get i).1, shiftT v (l.get i).2) := by
    conv_lhs => rw [mv, ofFn_word l, List.map_ofFn]
    rfl
  rw [e, val_ofFn, limit_shift hA hT s _ (ordered_tuple h)]
  rfl

theorem positive_real (hA : Basis R z D) (s : Selection R) {G : Points} {o : Ops} (pt : PointClauses s.S G o) {l : Wd} (h : Positive l) :
    val s.S (l.map (tM hA.conventions)).reverse = conj (val s.S l) := by
  have pn : Positive [] := ⟨⟨by simp, List.Pairwise.nil⟩, by simp⟩
  have g := fun c : Fin 2 → ℂ => (gram_fixed hA s c ![[], l] (fun i => by fin_cases i <;> [exact pn; exact h])).2
  have n := val_nil s pt
  have g1 := g ![1, 1]
  have g2 := g ![0, 1]
  have g3 := g ![1, Complex.I]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, List.map_nil, List.reverse_nil, List.nil_append,
    List.append_nil, n] at g1 g2 g3
  apply Complex.ext
  · simp at g3 g2 ⊢; linarith
  · simp at g1 g2 ⊢; linarith

theorem reverse_real (hA : Basis R z D) (hT : LatticeTranslation R) (s : Selection R) {G : Points} {o : Ops} (pt : PointClauses s.S G o) {l : Wd} (h : Ordered l) :
    val s.S (l.map (tM hA.conventions)).reverse = conj (val s.S l) := by
  obtain ⟨t, ht⟩ := mv_positive h
  have := positive_real hA s pt ht
  rwa [mv_tM, val_move hA hT s (rev_ordered _ h), val_move hA hT s h] at this

section
variable (hA : Basis R z D) (hT : LatticeTranslation R) (s : Selection R) {G : Points} {o : Ops} (pt : PointClauses s.S G o)
  (adj : ∀ V, D.θ 0 V - o.star V ∈ null G)
include hA hT pt adj

theorem real_fixed (l l' : Wd) (h : Ordered l) (h' : Reflected o l l') : val s.S l' = conj (val s.S l) := by
  rw [← reverse_real hA hT s pt h]
  exact (val_mod pt (rev_ordered _ h) (refl_mod hA.conventions adj h')).symm

omit hT in
theorem positive_fixed (n : ℕ) (c : Fin n → ℂ) (F F' : Fin n → Wd) (hF : ∀ i, Positive (F i)) (hF' : ∀ i, Reflected o (F i) (F' i)) :
    0 ≤ (form s.S c c F' F).re := by
  have := (gram_fixed hA s c F hF).1
  convert this using 2
  unfold form
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  refine (val_mod pt (tM_ordered _ (hF a) (hF b)) ?_).symm
  exact List.rel_append (refl_mod hA.conventions adj (hF' a)) (List.forall₂_same.2 fun p _ => ⟨by simp, rfl⟩)

theorem null_fixed (rot : RotationClauses G o) : ∀ V ∈ null G, o.star V ∈ null G := by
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
    have := real_fixed hA hT s pt adj _ _ hl hr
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

theorem involution_fixed (rot : RotationClauses G o) (V : Label) : o.star (o.star V) - V ∈ null G := by
  have ns := null_fixed hA hT s pt adj rot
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

end FixedWords

#print axioms FixedWords.val_move
#print axioms FixedWords.positive_real
#print axioms FixedWords.reverse_real
#print axioms FixedWords.real_fixed
#print axioms FixedWords.positive_fixed
#print axioms FixedWords.null_fixed
#print axioms FixedWords.involution_fixed
