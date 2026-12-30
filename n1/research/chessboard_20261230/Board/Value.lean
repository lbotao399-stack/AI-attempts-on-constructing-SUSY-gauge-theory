import Board.Centre

/-!
# Values of words in the limit theory

Linearity in each field, null labels, translations and reflections, for words with time-ordered supports.
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes MeasureTheory

noncomputable section
namespace Board

theorem timeOrdered_iff {w : Wd} : TimeOrdered (fun j => (w.get j).2) ↔ Ordered w := by
  unfold TimeOrdered Ordered
  rw [List.pairwise_iff_get]
  refine and_congr ⟨fun h p hp => ?_, fun h j => h _ (List.get_mem _ _)⟩ Iff.rfl
  obtain ⟨j, rfl⟩ := List.get_of_mem hp; exact h j

theorem val_eq (S : Schwinger) (w : Wd) {k : ℕ} (hk : w.length = k) :
    val S w = S k (fun j => (w.get (Fin.cast hk.symm j)).1) fun j => (w.get (Fin.cast hk.symm j)).2 := by
  subst hk; rfl

theorem val_map (S : Schwinger) (w : Wd) (F : Mark → Mark) :
    val S (w.map F) = S w.length (fun j => (F (w.get j)).1) fun j => (F (w.get j)).2 := by
  rw [val_eq S (w.map F) (List.length_map F)]
  congr 1 <;> funext j <;> simp

/-! ### Linearity -/

section linear
variable {P : Programme} (s : Selection P.R)

/-- The value of a word is a limit of lattice correlation functions. -/
theorem val_limit {w : Wd} (hw : Ordered w) : ∃ box : ℕ → ℂ,
    (∀ᶠ i in atTop, Tendsto (fun N => corrW P.R (s.p i) (s.c N) w) atTop (𝓝 (box i))) ∧ Tendsto box atTop (𝓝 (val s.S w)) := by
  obtain ⟨box, h⟩ := s.limit
  obtain ⟨h1, h2⟩ := h w.length (fun j => (w.get j).1) (fun j => (w.get j).2) (timeOrdered_iff.2 hw)
  exact ⟨_, h1, h2⟩

/-- Linear relations between the lattice correlation functions hold in the limit. -/
theorem val_linear {w₁ w₂ w₃ : Wd} {c : ℂ} (h₁ : Ordered w₁) (h₂ : Ordered w₂) (h₃ : Ordered w₃)
    (h : ∀ i N, corrW P.R i N w₃ = c * corrW P.R i N w₁ + corrW P.R i N w₂) : val s.S w₃ = c * val s.S w₁ + val s.S w₂ := by
  obtain ⟨b₁, a₁, l₁⟩ := val_limit s h₁
  obtain ⟨b₂, a₂, l₂⟩ := val_limit s h₂
  obtain ⟨b₃, a₃, l₃⟩ := val_limit s h₃
  refine tendsto_nhds_unique l₃ (((l₁.const_mul c).add l₂).congr' ?_)
  filter_upwards [a₁, a₂, a₃] with i a₁ a₂ a₃
  exact tendsto_nhds_unique (((a₁.const_mul c).add a₂).congr fun N => (h _ _).symm) a₃

theorem corrW_linear (R : Renormalization P.tr) (i N : ℕ) (u v : Wd) {p₁ p₂ p₃ : Mark} {c : ℂ}
    (h : R.field i N p₃.1 p₃.2 = c • R.field i N p₁.1 p₁.2 + R.field i N p₂.1 p₂.2) :
    corrW R i N (u ++ p₃ :: v) = c * corrW R i N (u ++ p₁ :: v) + corrW R i N (u ++ p₂ :: v) := by
  have good : ∀ w : Wd, (w.map fun p => R.field i N p.1 p.2).prod ∈ Compact.Good (P.tr.size i N) := fun w => good_list _ fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact Compact.good_field R i N _ _
  have e : ∀ p : Mark, corrW R i N (u ++ p :: v) = expect (P.tr.β i N) (P.tr.m i N)
      ((u.map fun p => R.field i N p.1 p.2).prod * R.field i N p.1 p.2 * (v.map fun p => R.field i N p.1 p.2).prod) := fun p => by
    rw [corrW_eq]
    refine congrArg _ (funext fun U => ?_)
    rw [Pi.mul_apply, Pi.mul_apply, list_eval, list_eval, List.map_append, List.prod_append, List.map_cons, List.prod_cons, mul_assoc]
  have g : ∀ p : Mark, (u.map fun p => R.field i N p.1 p.2).prod * R.field i N p.1 p.2 * (v.map fun p => R.field i N p.1 p.2).prod ∈
      Compact.Good (P.tr.size i N) := fun p => Compact.good_mul (Compact.good_mul (good u) (Compact.good_field R i N _ _)) (good v)
  rw [e, e, e, h, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    Compact.expect_add _ _ (Submodule.smul_mem _ _ (g p₁)) (g p₂), Compact.expect_smul]

/-- A relation between one field and two others. -/
theorem val_slot {u v : Wd} {p₁ p₂ p₃ : Mark} {c : ℂ} (h₁ : Ordered (u ++ p₁ :: v)) (h₂ : Ordered (u ++ p₂ :: v)) (h₃ : Ordered (u ++ p₃ :: v))
    (h : ∀ i N, P.R.field i N p₃.1 p₃.2 = c • P.R.field i N p₁.1 p₁.2 + P.R.field i N p₂.1 p₂.2) :
    val s.S (u ++ p₃ :: v) = c * val s.S (u ++ p₁ :: v) + val s.S (u ++ p₂ :: v) :=
  val_linear s h₁ h₂ h₃ fun i N => corrW_linear P.R i N u v (h i N)

/-- One field may be replaced by a field with smaller support. -/
theorem ordered_slot {u v : Wd} {p p' : Mark} (h : Ordered (u ++ p :: v)) (hp : tsupport p'.2 ⊆ tsupport p.2) : Ordered (u ++ p' :: v) := by
  refine ⟨fun q hq => ?_, ?_⟩
  · rcases List.mem_append.1 hq with hq | hq
    · exact h.1 q (List.mem_append_left _ hq)
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact (h.1 p (by simp)).isCompact.of_isClosed_subset (isClosed_tsupport _) hp
      · exact h.1 q (List.mem_append_right _ (List.mem_cons_of_mem _ hq))
  · have := h.2
    rw [List.pairwise_append, List.pairwise_cons] at this ⊢
    refine ⟨this.1, ⟨fun q hq x hx => this.2.1.1 q hq x (hp hx), this.2.1.2⟩, fun r hr q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact fun x hx y hy => this.2.2 r hr p List.mem_cons_self x hx y (hp hy)
    · exact this.2.2 r hr q (List.mem_cons_of_mem _ hq)

theorem val_label {u v : Wd} {V W : Label} {f : Test} (c : ℂ) (h : Ordered (u ++ (V, f) :: v)) :
    val s.S (u ++ (c • V + W, f) :: v) = c * val s.S (u ++ (V, f) :: v) + val s.S (u ++ (W, f) :: v) := by
  have o : ∀ V' : Label, Ordered (u ++ (V', f) :: v) := fun V' => ordered_slot h subset_rfl
  exact val_slot s (o V) (o W) (o _) fun i N => by simp only [Compact.field_add_left, Compact.field_smul_left]

end linear

/-! ### Kernels -/

section kernel
variable {S : Schwinger} {G : Points} {o : Ops}

theorem inj_of_ordered {k : ℕ} {f : Fin k → Test} (hf : TimeOrdered f) {x : Fin k → E4} (hx : ∏ j, f j (x j) ≠ 0) : Function.Injective x := by
  have h : ∀ j, x j ∈ tsupport (f j) := fun j => subset_tsupport _ fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  intro i j e
  by_contra n
  rcases lt_or_gt_of_ne n with l | l
  · have := hf.2 _ _ l _ (h i) _ (h j); rw [e] at this; exact lt_irrefl _ this
  · have := hf.2 _ _ l _ (h j) _ (h i); rw [e] at this; exact lt_irrefl _ this

/-- A null label gives zero. -/
theorem val_null (h : PointClauses S G o) {w : Wd} (hw : Ordered w) {p : Mark} (hp : p ∈ w) (hn : p.1 ∈ null G) : val S w = 0 := by
  obtain ⟨a, rfl⟩ := List.get_of_mem hp
  have hf := timeOrdered_iff.2 hw
  unfold val
  rw [h.kernel _ _ _ hf]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases h0 : ∏ j, (w.get j).2 (x j) = 0
  · beta_reduce; rw [h0, mul_zero]; rfl
  · have := hn w.length a (fun j => (w.get j).1) x (inj_of_ordered hf h0)
    rw [show update (fun j => (w.get j).1) a (w.get a).1 = fun j => (w.get j).1 from update_eq_self a fun j => (w.get j).1] at this
    beta_reduce; rw [this, zero_mul]; rfl

/-- Common translations. -/
theorem val_shift (h : PointClauses S G o) (ht : TranslationClause G) {w : Wd} (hw : Ordered w) (y : E4) (hw' : Ordered (w.map (shiftM y))) :
    val S (w.map (shiftM y)) = val S w := by
  have hf := timeOrdered_iff.2 hw
  have hf' : TimeOrdered fun j => (shiftM y (w.get j)).2 := by
    have := timeOrdered_iff.2 hw'
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · have := this.1 (Fin.cast (List.length_map _).symm j); simpa using this
    · have := this.2 (Fin.cast (List.length_map _).symm i) (Fin.cast (List.length_map _).symm j) hij; simpa using this
  rw [val_map]
  unfold val
  rw [h.kernel _ _ _ hf, h.kernel _ _ _ hf', ← integral_add_right_eq_self _ (fun _ => y : Fin w.length → E4)]
  let y' : Fin w.length → E4 := fun _ => y
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : ∀ j, (shiftM y (w.get j)).2 ((x + y') j) = (w.get j).2 (x j) := fun j => by
    show (w.get j).2 (x j + y - y) = _
    rw [add_sub_cancel_right]
  show G w.length (x + y') _ * ∏ j, (shiftM y (w.get j)).2 ((x + y') j) = _
  rw [Finset.prod_congr rfl fun j _ => e j]
  beta_reduce
  by_cases h0 : ∏ j, (w.get j).2 (x j) = 0
  · rw [h0, mul_zero, mul_zero]
  · congr 1
    exact ht _ y x _ (inj_of_ordered hf h0)

end kernel

/-! ### Words up to null labels -/

/-- The same test functions, and labels that differ by null labels. -/
def Same (G : Points) (w w' : Wd) : Prop := List.Forall₂ (fun p q => q.2 = p.2 ∧ p.1 - q.1 ∈ null G) w w'

theorem val_same {P : Programme} (s : Selection P.R) {G : Points} {o : Ops} (h : PointClauses s.S G o) {w w' : Wd} (hs : Same G w w') (hw : Ordered w) :
    Ordered w' ∧ val s.S w' = val s.S w := by
  have key : ∀ (v v' : Wd), Same G v v' → ∀ u : Wd, Ordered (u ++ v) → Ordered (u ++ v') ∧ val s.S (u ++ v') = val s.S (u ++ v) := by
    intro v v' hv
    induction hv with
    | nil => exact fun u hu => ⟨hu, rfl⟩
    | @cons p q v v' hpq hv ih =>
      intro u hu
      obtain ⟨V, f⟩ := p
      obtain ⟨W, g⟩ := q
      obtain ⟨h1, h2⟩ := hpq
      simp only at h1 h2
      subst h1
      have o1 : Ordered (u ++ (V - W, g) :: v) := ordered_slot hu subset_rfl
      have o2 : Ordered (u ++ (W, g) :: v) := ordered_slot hu subset_rfl
      have e1 := val_label s (W := W) 1 o1
      rw [one_smul, sub_add_cancel, val_null h o1 (by simp : (V - W, g) ∈ _) h2, mul_zero, zero_add] at e1
      have := ih (u ++ [(W, g)]) (by simpa using o2)
      simp only [List.append_assoc, List.singleton_append] at this
      exact ⟨this.1, this.2.trans e1.symm⟩
  exact key w w' hs [] hw

end Board
