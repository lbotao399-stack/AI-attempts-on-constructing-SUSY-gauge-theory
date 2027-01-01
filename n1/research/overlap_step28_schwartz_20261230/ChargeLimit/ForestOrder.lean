import ChargeLimit.WhitneyBlend

/-! The coordinate-ordered rooted forest inside every sixteen-site fine cell. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

def active (b : Bit) : Finset (Fin 4) := Finset.univ.filter (fun i => b i = true)

def Branch (b : Bit) (i : Fin 4) := ∀ j, i ≤ j → b j = false

@[simp] lemma mem_active : i ∈ active b ↔ b i = true := by simp [active]

lemma active_zero : active root = ∅ := by ext; simp [root]

lemma active_lo (b : Bit) (i : Fin 4) : active (lo b i) = (active b).erase i := by
  ext j
  by_cases h : j = i
  · simp [h]
  simp [h,lo_ne h]

lemma nonempty (hb : b ≠ root) : (active b).Nonempty := by
  contrapose! hb
  funext i
  have h : i ∉ active b := by simp [hb]
  simpa [root] using h

def top (b : Bit) (hb : b ≠ root) := (active b).max' (nonempty hb)

lemma top_on (hb : b ≠ root) : b (top b hb) = true :=
  mem_active.mp (Finset.max'_mem _ _)

lemma below (hb : b ≠ root) (h : b i = true) : i ≤ top b hb :=
  Finset.le_max' _ i (mem_active.mpr h)

lemma top_branch (hb : b ≠ root) : Branch (lo b (top b hb)) (top b hb) := by
  intro j hj
  rcases hj.eq_or_lt with h|h
  · simp [h]
  rw [lo_ne h.ne']
  exact Bool.eq_false_iff.mpr (fun he => (below hb he).not_gt h)

lemma smaller (hb : b ≠ root) :
    (active (lo b (top b hb))).card < (active b).card := by
  rw [active_lo]
  exact Finset.card_erase_lt_of_mem (mem_active.mpr (top_on hb))

lemma Branch.low (h : Branch b i) : b i = false := h i le_rfl

lemma Branch.not_root (b : Bit) (i : Fin 4) : hi b i ≠ root := by
  intro e
  have hn := congrFun e i
  simp [root] at hn

lemma Branch.top_hi (h : Branch b i) (hb : hi b i ≠ root) : top (hi b i) hb = i := by
  apply le_antisymm _ (below hb (hi_self b i))
  by_contra! hn
  have ht := top_on hb
  rw [hi_ne hn.ne',h _ hn.le] at ht
  contradiction

lemma lo_hi (b : Bit) (i : Fin 4) : lo (hi b i) i = lo b i := Function.update_idem ..

lemma hi_lo (h : b i = true) : hi (lo b i) i = b := by
  rw [Whitney.hi,Whitney.lo,Function.update_idem,← h,Function.update_eq_self]

lemma Branch.higher (h : Branch b j) (hij : i < j) : Branch (hi b i) j := by
  intro k hk
  rw [hi_ne (hij.trans_le hk).ne',h k hk]

lemma Branch.lower (h : Branch b j) (i : Fin 4) : Branch (lo b i) j := by
  intro k hk
  by_cases he : k = i
  · simp [he]
  rw [lo_ne he,h k hk]

end ChargeLimit.Forest
