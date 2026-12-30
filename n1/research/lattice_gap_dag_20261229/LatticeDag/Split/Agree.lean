import LatticeDag.Split.Root
/-!
# One `G` is enough

`AfterWords` asks its leaves for every function `G` that represents the words and is smooth at different points. Two such `G` agree at different points
(`points_unique`), and no leaf looks at other points. So it is the same to prove the leaves for one `G` (`after_iff`). Found by the reviewer of the root theorem.
-/
noncomputable section
namespace LatticeDag.Split.Agreement
open Filter Topology Function MeasureTheory GoT LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Construct LatticeDag.NameList

def Agree (G G' : Points) : Prop := ∀ k x V, Injective x → G k x V = G' k x V
theorem Agree.symm {G G' : Points} (h : Agree G G') : Agree G' G := fun k x V hx => (h k x V hx).symm

theorem null_eq {G G' : Points} (h : Agree G G') : null G = null G' := by
  ext V
  exact forall₄_congr fun k i V' x => forall_congr' fun hx => by rw [h k x _ hx]

theorem move_inj {k : ℕ} (A B : SL2) {x x' : Fin k → E4} (hx : Injective x) (h : ∀ j, euc (x' j) = A.1 * euc (x j) * B.1.transpose) : Injective x' := by
  intro i j e
  have h1 := h i
  rw [e, h j] at h1
  have a : IsUnit A.1 := by rw [Matrix.isUnit_iff_isUnit_det, A.2]; exact isUnit_one
  have b : IsUnit B.1.transpose := by rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, B.2]; exact isUnit_one
  exact hx (LatticeDag.Xi.euc_inj (a.mul_left_cancel (b.mul_right_cancel h1))).symm

theorem int_eq {G G' : Points} (h : Agree G G') {k : ℕ} (V) (f : Fin k → Test) (hf : ∀ x : Fin k → E4, (∀ j, x j ∈ tsupport (f j)) → Injective x) :
    ∫ x : Fin k → E4, G k x V * ∏ j, f j (x j) = ∫ x : Fin k → E4, G' k x V * ∏ j, f j (x j) := by
  congr 1; funext x
  by_cases c : ∀ j, x j ∈ tsupport (f j)
  · rw [h k x V (hf x c)]
  · push_neg at c
    obtain ⟨j, hj⟩ := c
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_nmem_tsupport (f := ⇑(f j)) hj), mul_zero, mul_zero]

theorem time_inj {k : ℕ} {f : Fin k → Test} (h : TimeOrdered f) (x : Fin k → E4) (hx : ∀ j, x j ∈ tsupport (f j)) : Injective x := by
  intro i j e
  rcases lt_trichotomy i j with c | c | c
  · exact absurd (h.2 i j c _ (hx i) _ (hx j)) (by rw [e]; exact lt_irrefl _)
  · exact c
  · exact absurd (h.2 j i c _ (hx j) _ (hx i)) (by rw [e]; exact lt_irrefl _)

theorem near_inj {k : ℕ} {x : Fin k → E4} (hx : Injective x) (j : Fin k) (v : E4) : ∀ᶠ t : ℝ in 𝓝 0, Injective (update x j (x j + t • v)) := by
  have c : Continuous fun t : ℝ => update x j (x j + t • v) := continuous_const.update j (by fun_prop)
  have o : IsOpen {y : Fin k → E4 | Injective y} := by
    have : {y : Fin k → E4 | Injective y} = ⋂ i, ⋂ l, {y | y i = y l → i = l} := by ext; simp [Injective]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l => ?_
    by_cases e : i = l
    · simp [e]
    · simpa [e] using (isOpen_ne_fun (continuous_apply i) (continuous_apply l) : IsOpen {y : Fin k → E4 | y i ≠ y l})
  exact (o.preimage c).mem_nhds (by simpa using hx)

theorem der {G G' : Points} (h : Agree G G') {o : Ops} (d : DerivativeClause G o) : DerivativeClause G' o := fun k j V x μ hx => by
  have a := d k j V x μ hx
  rw [h k x _ hx] at a
  exact a.congr_of_eventuallyEq ((near_inj hx j _).mono fun t ht => (h k _ V ht).symm)

theorem points {S : Schwinger} {G G' : Points} (h : Agree G G') {o : Ops} (d : PointClauses S G o) : PointClauses S G' o where
  empty := d.empty
  smooth k V := (d.smooth k V).congr fun x hx => (h k x V hx).symm
  kernel k V f hf := (d.kernel k V f hf).trans (int_eq h V f (time_inj hf))
  even k i j e V x hx p := by rw [← h _ _ _ (hx.comp (Equiv.injective _)), ← h _ _ _ hx]; exact d.even k i j e V x hx p
  odd k i j e V x hx p q := by rw [← h _ _ _ (hx.comp (Equiv.injective _)), ← h _ _ _ hx]; exact d.odd k i j e V x hx p q

theorem trans {G G' : Points} (h : Agree G G') (d : TranslationClause G) : TranslationClause G' := fun k y x V hx => by
  rw [← h _ _ _ hx, ← h _ _ _ fun i j e => hx (add_right_cancel e)]; exact d k y x V hx

theorem rot {G G' : Points} (h : Agree G G') {o : Ops} (d : RotationClauses G o) : RotationClauses G' o where
  covariant k A B ha hb x x' hx e V := by rw [← h _ _ _ hx, ← h _ _ _ (move_inj A B hx e)]; exact d.covariant k A B ha hb x x' hx e V
  null_rot := null_eq h ▸ d.null_rot
  star_rot := null_eq h ▸ d.star_rot

theorem refl {S : Schwinger} {G G' : Points} (h : Agree G G') {o : Ops} (d : ReflectionClauses S G o) : ReflectionClauses S G' o :=
  ⟨d.positive, d.real, d.bounded, null_eq h ▸ d.null_star, null_eq h ▸ d.star_star⟩

theorem builtOf {S : Schwinger} {G G' : Points} (h : Agree G G') {o : Ops} {M : Mixture} (b : Built S G o M) : Built S G' o M :=
  { b with
    value := fun k V x hx => (b.value k V x hx).trans (h k x V fun i j e => by
      rcases lt_trichotomy i j with c | c | c
      · exact absurd (hx i j c) (by rw [e]; exact lt_irrefl _)
      · exact c
      · exact absurd (hx j i c) (by rw [e]; exact lt_irrefl _))
    ker := null_eq h ▸ b.ker }

variable {P : Programme} {o : Selection P.R → Ops} {G G' : Selection P.R → Points}

theorem chosen_iff (h : ∀ s, Agree (G s) (G' s)) : Chosen P ⟨o, G⟩ ↔ Chosen P ⟨o, G'⟩ :=
  ⟨fun c s ⟨M, b⟩ => builtOf (h s) (c s ⟨M, builtOf (h s).symm b⟩), fun c s ⟨M, b⟩ => builtOf (h s).symm (c s ⟨M, builtOf (h s) b⟩)⟩

theorem small_points (h : ∀ s, Agree (G s) (G' s)) {n : Names} (p : SmallPoints P ⟨o, G⟩ n) : SmallPoints P ⟨o, G'⟩ n where
  labels c b := ⟨fun s => null_eq (h s) ▸ (p.labels c b).full_turn s, fun s => null_eq (h s) ▸ (p.labels c b).reflected s⟩
  der s := der (h s) (p.der s)
  chess z D a b c d e f g := p.chess z D a b (fun s V => null_eq (h s) ▸ c s V) (fun s => points (h s).symm (d s)) (fun s => trans (h s).symm (e s)) (fun s => refl (h s).symm (f s)) g
  free := p.free
  equations s k := by have := p.equations s k; change _ ≤ Module.finrank ℂ ↥(null (G s) ⊓ Label.dim k) at this; rwa [null_eq (h s)] at this
  descends s := null_eq (h s) ▸ p.descends s

theorem sepWords (h : ∀ s, Agree (G s) (G' s)) (w : Xi.SeparatedWords P ⟨o, G⟩) : Xi.SeparatedWords P ⟨o, G'⟩ := fun s k V f hf => by
  have := w s k V f hf
  rwa [int_eq (h s) V f fun x hx => Xi.box_inj hf fun j _ => hx j] at this

theorem small_limit (h : ∀ s, Agree (G s) (G' s)) {X : LatticeGap.Xi.Auxiliary P} {n : Names} {r : Ordered.Fields P} (l : SmallLimit P ⟨o, G⟩ X n r) : SmallLimit P ⟨o, G'⟩ X n r :=
  { l with
    loc := fun a b => l.loc (sepWords (fun s => (h s).symm) a) fun s => der (h s).symm (b s)
    charge := l.charge.imp fun _ k => ⟨k.order, k.dim, k.rot, k.φ, k.Jb, k.words⟩ }

/-- `AfterWords` for all admissible `G` is the same as for one. -/
theorem after_iff {op : Selection P.R → Moves} {X : LatticeGap.Xi.Auxiliary P} {n : Names} {r : Ordered.Fields P}
    (w : Ordered.SeparatedWordsO P r.R ⟨opsOf op, G⟩) (m : SmoothPoints (P := P) ⟨opsOf op, G⟩) :
    AfterWords P op X n r ↔ SmallPoints P ⟨opsOf op, G⟩ n ∧ ∀ t : Selection P.R → Mixture, Chosen (withLimit P t) ⟨opsOf op, G⟩ → Named (withLimit P t) n →
      LatticeDag.Action.Supplied (withLimit P t) → SmallLimit (withLimit P t) ⟨opsOf op, G⟩ (auxOf X t) n (fieldsOf r t) := by
  refine ⟨fun a => ⟨a.points G w m, a.limit G w m⟩, fun a => ⟨fun G' w' m' => ?_, fun G' w' m' t c na su => ?_⟩⟩ <;>
    have h : ∀ s, Agree (G s) (G' s) := fun s k x V hx => points_unique w w' m m' s k V hx
  · exact small_points h a.1
  · exact small_limit (P := withLimit P t) h (a.2 t ((chosen_iff (P := withLimit P t) h).2 c) na su)

end LatticeDag.Split.Agreement
