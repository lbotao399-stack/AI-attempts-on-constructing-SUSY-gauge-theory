import OddSplit
import Recon.Compose.Points
import Recon.Proof.WordSpace

/-! # `OneField` from `OneFieldNear`

A partition of the support of the first function reduces to short supports in time. Both sides are additive in the first function.
-/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon.One

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- A function that is continuous near the supports has integrable products with test functions. -/
theorem integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ} {O : Set (Fin k → E4)} {F : (Fin k → E4) → E}
    (hF : ContinuousOn F O) (f : Fin k → Test) (c : ∀ j, HasCompactSupport (f j)) (s : (Set.univ.pi fun j => tsupport (f j)) ⊆ O) :
    Integrable fun x => (∏ j, f j (x j)) • F x := by
  have zero (x : Fin k → E4) (hx : x ∉ Set.univ.pi fun j => tsupport (f j)) : ∏ j, f j (x j) = 0 := by
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport (f := f j) hj)
  have s' : Function.support (fun x => (∏ j, f j (x j)) • F x) ⊆ Set.univ.pi fun j => tsupport (f j) := fun x hx => by
    by_contra n; exact hx (by simp [zero x n])
  rw [← integrableOn_iff_integrable_of_support_subset s']
  have cp : Continuous fun x : Fin k → E4 => ∏ j, f j (x j) :=
    continuous_finsetProd _ fun j _ => (f j).continuous.comp (continuous_apply j)
  exact (cp.continuousOn.smul (hF.mono s)).integrableOn_compact (isCompact_univ_pi c)

theorem timeOrdered_word {k : ℕ} {V : Fin k → Label} {f : Fin k → Test} (h : Ordered (word V f)) : TimeOrdered f := by
  refine ⟨fun j => h.1 (V j, f j) (by rw [word, List.mem_ofFn]; exact ⟨j, rfl⟩), fun i j ij => ?_⟩
  exact List.pairwise_ofFn.mp h.2 ij

/-- The value of a word is additive in the function of one letter. -/
theorem val_add {S : Schwinger Label} {G : Points Label} {o : Ops Label} (ax : Axioms S G o) (l : Wd Label) {k : ℕ} (V : Fin (k + 1) → Label) (g : Fin k → Test) (h h' : Test)
    (o1 : Ordered (l ++ word V (Fin.cons h g))) (o2 : Ordered (l ++ word V (Fin.cons h' g))) (o3 : Ordered (l ++ word V (Fin.cons (h + h') g))) :
    val S (l ++ word V (Fin.cons (h + h') g)) = val S (l ++ word V (Fin.cons h g)) + val S (l ++ word V (Fin.cons h' g)) := by
  let V1 : Fin l.length → Label := fun j => (l.get j).1
  let f1 : Fin l.length → Test := fun j => (l.get j).2
  have e (q : Test) : l ++ word V (Fin.cons q g) = word (Fin.append V1 V) (Fin.append f1 (Fin.cons q g)) := by
    have a : l = word V1 f1 := by simp [word, V1, f1]
    conv_lhs => rw [a]
    rw [word, word, word, ← List.ofFn_fin_append]
    congr 1; funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  rw [e] at o1 o2 o3
  rw [e, e, e, val_word, val_word, val_word]
  have t1 := timeOrdered_word o1
  have t2 := timeOrdered_word o2
  rw [ax.points.kernel _ _ _ t1, ax.points.kernel _ _ _ t2, ax.points.kernel _ _ _ (timeOrdered_word o3)]
  have int {f} (t : TimeOrdered f) : Integrable fun x => G _ x (Fin.append V1 V) * ∏ j, f j (x j) := by
    have := integrable (ax.points.smooth _ (Fin.append V1 V)).continuousOn f t.1 fun x hx =>
      later_inj fun i j ij => t.2 i j ij _ (hx i trivial) _ (hx j trivial)
    simpa only [smul_eq_mul, mul_comm] using this
  rw [← integral_add (int t1) (int t2)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, _root_.add_apply]
  ring

theorem positive_cons {k : ℕ} {V : Fin (k + 1) → Label} {h h' : Test} {g : Fin k → Test} (p : Positive (word V (Fin.cons h g)))
    (c : HasCompactSupport h') (s : ∀ x ∈ tsupport h', 0 < x 0 ∧ ∀ j, ∀ y ∈ tsupport (g j), x 0 < y 0) : Positive (word V (Fin.cons h' g)) := by
  simp only [word, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] at p ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact c
    · exact p.1.1 q (List.mem_cons_of_mem _ hq)
  · refine List.pairwise_cons.mpr ⟨fun q hq x hx y hy => ?_, (List.pairwise_cons.mp p.1.2).2⟩
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hq
    exact (s x hx).2 j y hy
  · intro q hq x hx
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (s x hx).1
    · exact p.2 q (List.mem_cons_of_mem _ hq) x hx

theorem sub {k : ℕ} {V : Fin k → Label} {f : Fin k → Test} (p : Positive (word V f)) : (Set.univ.pi fun j => tsupport (f j)) ⊆ later k := fun x hx =>
  ⟨fun i j ij => (timeOrdered_word p.1).2 i j ij _ (hx i trivial) _ (hx j trivial),
    fun j => p.2 (V j, f j) (by rw [word, List.mem_ofFn]; exact ⟨j, rfl⟩) _ (hx j trivial)⟩

/-- The scalar products with one word. `B` is the matrix element of the vectors at Euclidean points. -/
theorem all_times {S : Schwinger Label} {G : Points Label} {o : Ops Label} (ax : Axioms S G o) (K : Space S o) {F : Wd Label} (pF : Positive F) {k : ℕ} (V : Fin (k + 1) → Label)
    (q : Test) (g : Fin k → Test) (p0 : Positive (word V (Fin.cons q g))) (B : (Fin (k + 1) → E4) → ℂ) (cB : ContinuousOn B (later (k + 1)))
    (near : ∀ τ > 0, (∀ j, ∀ x ∈ tsupport (g j), τ < x 0) → ∃ δ > 0, ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0 - τ| < δ) →
      Positive (word V (Fin.cons h g)) ∧ ⟪K.cls F, K.cls (word V (Fin.cons h g))⟫_ℂ = ∫ x : Fin (k + 1) → E4, (h (x 0) * ∏ j, g j (x j.succ)) * B x) :
    ⟪K.cls F, K.cls (word V (Fin.cons q g))⟫_ℂ = ∫ x : Fin (k + 1) → E4, (q (x 0) * ∏ j, g j (x j.succ)) * B x := by
  let P (h : Test) : Prop := HasCompactSupport h ∧ (∀ x ∈ tsupport h, 0 < x 0 ∧ ∀ j, ∀ y ∈ tsupport (g j), x 0 < y 0) ∧
    val S (WordSpaceForm.rw' o F ++ word V (Fin.cons h g)) = ∫ x : Fin (k + 1) → E4, (h (x 0) * ∏ j, g j (x j.succ)) * B x
  have ps {h : Test} (c : HasCompactSupport h) (s : ∀ x ∈ tsupport h, 0 < x 0 ∧ ∀ j, ∀ y ∈ tsupport (g j), x 0 < y 0) := positive_cons p0 c s
  have ip {h : Test} (p : Positive (word V (Fin.cons h g))) := K.inner_cls F _ _ pF p (WordSpaceForm.reflected o F)
  have od {h : Test} (p : Positive (word V (Fin.cons h g))) := WordSpaceForm.ordered_append o pF p
  have info {h : Test} (p : Positive (word V (Fin.cons h g))) : ∀ x ∈ tsupport h, 0 < x 0 ∧ ∀ j, ∀ y ∈ tsupport (g j), x 0 < y 0 := fun x hx =>
    ⟨p.2 (V 0, h) (by simp [word]) x hx, fun j y hy => (timeOrdered_word p.1).2 0 j.succ (Fin.succ_pos j) x (by simpa using hx) y (by simpa using hy)⟩
  have intJ {h : Test} (p : Positive (word V (Fin.cons h g))) : Integrable fun x : Fin (k + 1) → E4 => (h (x 0) * ∏ j, g j (x j.succ)) * B x := by
    have := integrable cB _ (timeOrdered_word p.1).1 (sub p)
    simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_eq_mul] using this
  have add : ∀ h h', P h → P h' → P (h + h') := by
    rintro h h' ⟨c, s, e⟩ ⟨c', s', e'⟩
    have su : tsupport (h + h') ⊆ tsupport h ∪ tsupport h' := tsupport_add (f := (h : E4 → ℂ)) (g := h')
    have s'' : ∀ x ∈ tsupport (h + h'), 0 < x 0 ∧ ∀ j, ∀ y ∈ tsupport (g j), x 0 < y 0 := fun x hx => (su hx).elim (s x) (s' x)
    have c'' : HasCompactSupport (h + h') := HasCompactSupport.add (f := (h : E4 → ℂ)) c c'
    refine ⟨c'', s'', ?_⟩
    rw [val_add ax _ V g h h' (od (ps c s)) (od (ps c' s')) (od (ps c'' s'')), e, e', ← integral_add (intJ (ps c s)) (intJ (ps c' s'))]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [_root_.add_apply]; ring)
  have zero : P 0 := by
    have ts : tsupport ((0 : Test) : E4 → ℂ) = ∅ := tsupport_eq_empty_iff.mpr rfl
    have c0 : HasCompactSupport ((0 : Test) : E4 → ℂ) := HasCompactSupport.zero
    have s0 : ∀ x ∈ tsupport ((0 : Test) : E4 → ℂ), 0 < x 0 ∧ ∀ j, ∀ y ∈ tsupport (g j), x 0 < y 0 := by rw [ts]; exact fun x hx => hx.elim
    refine ⟨c0, s0, ?_⟩
    have d := val_add ax _ V g 0 0 (od (ps c0 s0)) (od (ps c0 s0)) (by rw [add_zero]; exact od (ps c0 s0))
    rw [add_zero] at d
    rw [left_eq_add.mp d]; simp
  have t0 : HasCompactSupport q := by simpa using (timeOrdered_word p0.1).1 0
  obtain ⟨O, _, hO, h⟩ := OddLocal.glue P zero add t0 fun x hx => by
    obtain ⟨δ, d0, hd⟩ := near (x 0) (info p0 x hx).1 fun j => (info p0 x hx).2 j
    refine ⟨{y | |y 0 - x 0| < δ}, isOpen_lt (by fun_prop) continuous_const, by simpa using d0, fun h ch sh => ?_⟩
    obtain ⟨p, e⟩ := hd h ch fun y hy => sh hy
    exact ⟨ch, info p, by rw [← e]; exact (ip p).symm⟩
  rw [← (h q t0 hO).2.2]
  exact ip p0

/-- The node, from the node for short supports -/
theorem oneField (near : OneFieldNear Label) : OneField Label := by
  intro S G o ax K U Ω φ a q c κ hκ A pA k V av f pf
  have fe : f = Fin.cons (f 0) fun j => f j.succ := (Fin.cons_self_tail f).symm
  have t := timeOrdered_word pf.1
  have tail : Positive (word (fun j => V j.succ) fun j => f j.succ) := by
    have p := pf
    simp only [word, List.ofFn_succ] at p
    exact ⟨⟨fun q hq => p.1.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp p.1.2).2⟩, fun q hq => p.2 q (List.mem_cons_of_mem _ hq)⟩
  have cA : ContinuousOn (fun x => (A (k + 1) V (euclid x) : K.H)) (later (k + 1)) :=
    (pA.cont (k + 1) V).comp euclid_continuous.continuousOn fun x hx => euclid_memP hx
  have main (F : Wd Label) (pF : Positive F) :
      ⟪K.cls F, K.cls (word V f)⟫_ℂ = ⟪K.cls F, ∫ x : Fin (k + 1) → E4, (∏ j, f j (x j)) • (A (k + 1) V (euclid x) : K.H)⟫_ℂ := by
    have r := all_times ax K pF V (f 0) (fun j => f j.succ) (by rw [← fe]; exact pf) (fun x => ⟪K.cls F, (A (k + 1) V (euclid x) : K.H)⟫_ℂ)
      (continuousOn_const.inner cA) (near S G o ax K U Ω φ a q c κ hκ A pA k V av F pF _ tail)
    rw [← fe] at r
    rw [r, ← integral_inner (integrable cA f t.1 (sub pf))]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [inner_smul_right, Fin.prod_univ_succ])
  refine K.dense.eq_of_inner_right (𝕜 := ℂ) fun v hv => ?_
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [inner_add_left] at hx hy ⊢; rw [hx, hy]
  | smul c x _ hx => simp only [inner_smul_left] at hx ⊢; rw [hx]
  | mem x hx => obtain ⟨F, pF, rfl⟩ := hx; exact main F pF

end Recon.One
