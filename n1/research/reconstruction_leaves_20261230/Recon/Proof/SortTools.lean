import Recon.Stmt.FreeScalar
import Recon.Proof.FreeTools

/-!
# Weights of words, selection of a weight, and the numbers in `Sorted`

* `Name.lw`, `Name.rw`, `lws`, `rws`: the weights of a letter and of a word as integers; `lw_word`, `rw_word`.
* `select`: a vector of weight `l` in the span of weight vectors is in the span of those of weight `l`. `select_word`: for words.
* `sorted_rw`, `sorted_lw`: from `Sorted`, an invariant of weight at most `11` is a combination of `two s t`, `three s t r` with good types, and
  with the weights and the dimension as equations between numbers (`Ty.lw`, `Ty.rw`, `Ty.wt`, `Ty.Good`, `Ty.good_iff`, `Ty.wt_eq`).
* `all_words`: `Alg` is the span of all words.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-! ## The weights as integers -/

/-- Undotted weight of a letter: the exponent of `μ₁` minus that of `μ₀`. -/
def nlw (l : Name) : ℤ := l.2.2.1 1 - l.2.2.1 0
/-- Dotted weight of a letter: the exponent of `μ̄₁` minus that of `μ̄₀`. -/
def nrw (l : Name) : ℤ := l.2.2.2 1 - l.2.2.2 0
def lws (L : List Name) : ℤ := (L.map nlw).sum
def rws (L : List Name) : ℤ := (L.map nrw).sum

def Ty.lw (t : Ty) : ℤ := t.2.1 1 - t.2.1 0
def Ty.rw (t : Ty) : ℤ := t.2.2 1 - t.2.2 0
def Ty.Good (t : Ty) : Prop := (t.nm 0).Good
def Ty.wt (t : Ty) : ℕ := (t.nm 0).wt

theorem Ty.good_iff (t : Ty) : t.Good ↔ (t.2.1 0 + t.2.1 1 : ℤ) - (t.2.2 0 + t.2.2 1) = ![1, -1, 2, -2] t.1 := by
  simp [Ty.Good, Name.Good, Ty.nm, Fin.sum_univ_two]
theorem Ty.wt_eq (t : Ty) : t.wt = t.2.1 0 + t.2.1 1 + (t.2.2 0 + t.2.2 1) + 2 := by simp [Ty.wt, Name.wt, Ty.nm, Fin.sum_univ_two]
theorem good_wt {l : Name} (h : l.Good) : 3 ≤ l.wt := by
  obtain ⟨t, c, a, b⟩ := l
  simp only [Name.Good, Name.wt, Fin.sum_univ_two] at h ⊢
  fin_cases t <;> simp at h <;> omega

theorem rS_dg_poly (w : ℂˣ) (l : Name) : rS (Sl2.dg w, 1) l.poly = ((w ^ nlw l : ℂˣ) : ℂ) • l.poly := by
  have e : ((Sl2.dg w)⁻¹).1 = !![((w⁻¹ : ℂˣ) : ℂ), 0; 0, (w : ℂ)] := LatticeDag.Ring.inv_dg w
  have h0 : rS (Sl2.dg w, 1) (μ 0) = ((w⁻¹ : ℂˣ) : ℂ) • μ 0 := by rw [rS_μ]; simp only [e]; simp [Fin.sum_univ_two]
  have h1 : rS (Sl2.dg w, 1) (μ 1) = (w : ℂ) • μ 1 := by rw [rS_μ]; simp only [e]; simp [Fin.sum_univ_two]
  rw [Name.poly, map_mul, Fin.prod_univ_two, Fin.prod_univ_two, map_mul, map_mul]
  simp only [map_pow, rS_μb_left, h0, h1, _root_.smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  simp [nlw, _root_.zpow_sub, mul_comm]

theorem rS_dg_poly' (w : ℂˣ) (l : Name) : rS (1, Sl2.dg w) l.poly = ((w ^ nrw l : ℂˣ) : ℂ) • l.poly := by
  have e : ((Sl2.dg w)⁻¹).1 = !![((w⁻¹ : ℂˣ) : ℂ), 0; 0, (w : ℂ)] := LatticeDag.Ring.inv_dg w
  have h0 : rS (1, Sl2.dg w) (μb 0) = ((w⁻¹ : ℂˣ) : ℂ) • μb 0 := by rw [rS_μb]; simp only [e]; simp [Fin.sum_univ_two]
  have h1 : rS (1, Sl2.dg w) (μb 1) = (w : ℂ) • μb 1 := by rw [rS_μb]; simp only [e]; simp [Fin.sum_univ_two]
  rw [Name.poly, map_mul, Fin.prod_univ_two, Fin.prod_univ_two, map_mul, map_mul]
  simp only [map_pow, rS_μ_right, h0, h1, _root_.smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  simp [nrw, _root_.zpow_sub, mul_comm]

/-- A rotation that multiplies the polynomial of a letter multiplies the letter. -/
theorem rotA_letter {g : GoT.SL2 × GoT.SL2} {l : Name} {r : ℂ} (h : rS g l.poly = r • l.poly) : rotA g l.letter = r • l.letter := by
  obtain ⟨t, c, a⟩ := l
  fin_cases t
  · change rotA g (lam c _) = r • lam c _; rw [rotA_lam, ← lam_smul]; exact congrArg _ h
  · change rotA g (lamb c _) = r • lamb c _; rw [rotA_lamb, ← lamb_smul]; exact congrArg _ h
  · change rotA g (Ff c _) = r • Ff c _; rw [rotA_Ff, ← Ff_smul]; exact congrArg _ h
  · change rotA g (Fbar c _) = r • Fbar c _; rw [rotA_Fbar, ← Fbar_smul]; exact congrArg _ h

theorem lw_letter (l : Name) : LW (nlw l) l.letter := fun w => rotA_letter (rS_dg_poly w l)
theorem rw_letter (l : Name) : RW (nrw l) l.letter := fun w => rotA_letter (rS_dg_poly' w l)

section
variable {l r : ℤ} {x y : Alg}
theorem LW.mul (h : LW l x) (h' : LW r y) : LW (l + r) (x * y) := fun w => by
  rw [map_mul, h, h', smul_mul_smul_comm, _root_.zpow_add, Units.val_mul]
theorem RW.mul (h : RW l x) (h' : RW r y) : RW (l + r) (x * y) := fun w => by
  rw [map_mul, h, h', smul_mul_smul_comm, _root_.zpow_add, Units.val_mul]
theorem LW.smul (h : LW l x) (c : ℂ) : LW l (c • x) := fun w => by rw [map_smul, h, smul_comm]
theorem RW.smul (h : RW l x) (c : ℂ) : RW l (c • x) := fun w => by rw [map_smul, h, smul_comm]
theorem LW.sum {ι : Type*} {s : Finset ι} {f : ι → Alg} (h : ∀ i ∈ s, LW l (f i)) : LW l (∑ i ∈ s, f i) := fun w => by
  rw [map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun i hi => h i hi w
theorem RW.sum {ι : Type*} {s : Finset ι} {f : ι → Alg} (h : ∀ i ∈ s, RW l (f i)) : RW l (∑ i ∈ s, f i) := fun w => by
  rw [map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun i hi => h i hi w
/-- A nonzero vector has one weight. -/
theorem LW.unique (h : LW l x) (h' : LW r x) (x0 : x ≠ 0) : l = r := by
  by_contra hn
  have := Sl2.zpow_zero (s := {l, r}) (Y := fun k => if k = l then x else -x) (fun z => ?_) l (by simp)
  · exact x0 (by simpa using this)
  · rw [Finset.sum_pair hn]; beta_reduce
    rw [if_pos rfl, if_neg (Ne.symm hn), smul_neg, ← h z, ← h' z, add_neg_cancel]
theorem RW.unique (h : RW l x) (h' : RW r x) (x0 : x ≠ 0) : l = r := by
  by_contra hn
  have := Sl2.zpow_zero (s := {l, r}) (Y := fun k => if k = l then x else -x) (fun z => ?_) l (by simp)
  · exact x0 (by simpa using this)
  · rw [Finset.sum_pair hn]; beta_reduce
    rw [if_pos rfl, if_neg (Ne.symm hn), smul_neg, ← h z, ← h' z, add_neg_cancel]
theorem LInv.lw (h : LInv x) : LW 0 x := fun w => by rw [h]; simp
end

theorem lw_word (L : List Name) : LW (lws L) (word L) := by
  induction L with
  | nil => intro w; simp [word, lws]
  | cons a L ih => simpa [word, lws] using (lw_letter a).mul ih
theorem rw_word (L : List Name) : RW (rws L) (word L) := by
  induction L with
  | nil => intro w; simp [word, rws]
  | cons a L ih => simpa [word, rws] using (rw_letter a).mul ih

theorem lw_two (s t : Ty) : LW (s.lw + t.lw) (two s t) := .sum fun c _ => (lw_letter (s.nm c)).mul (lw_letter (t.nm c))
theorem rw_two (s t : Ty) : RW (s.rw + t.rw) (two s t) := .sum fun c _ => (rw_letter (s.nm c)).mul (rw_letter (t.nm c))
theorem lw_three (s t r : Ty) : LW (s.lw + t.lw + r.lw) (three s t r) :=
  .sum fun p _ => (((lw_letter (s.nm (p 0))).mul (lw_letter (t.nm (p 1)))).mul (lw_letter (r.nm (p 2)))).smul _
theorem rw_three (s t r : Ty) : RW (s.rw + t.rw + r.rw) (three s t r) :=
  .sum fun p _ => (((rw_letter (s.nm (p 0))).mul (rw_letter (t.nm (p 1)))).mul (rw_letter (r.nm (p 2)))).smul _

/-! ## Selection of a weight -/

/-- **Selection.** If `x` has weight `l` and is a combination of vectors `f i`, `i ∈ S`, of weights `k i`, then those with `k i = l` are enough. -/
theorem select {V ι : Type*} [AddCommGroup V] [Module ℂ V] (ρ : ℂˣ → V →ₗ[ℂ] V) {f : ι → V} {k : ι → ℤ} {S : Set ι}
    (hk : ∀ i ∈ S, ∀ w, ρ w (f i) = ((w ^ k i : ℂˣ) : ℂ) • f i) {l : ℤ} {x : V} (hx : x ∈ Submodule.span ℂ (f '' S))
    (h : ∀ w, ρ w x = ((w ^ l : ℂˣ) : ℂ) • x) : x ∈ Submodule.span ℂ (f '' {i ∈ S | k i = l}) := by
  classical
  let M (j : ℤ) : Submodule ℂ V := Submodule.span ℂ (f '' {i ∈ S | k i = j})
  have hM : ∀ j, ∀ y ∈ M j, ∀ w, ρ w y = ((w ^ j : ℂˣ) : ℂ) • y := fun j y hy w => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, ⟨hi, rfl⟩, rfl⟩ := hy; exact hk i hi w
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
    | smul c a _ ha => rw [map_smul, ha, smul_comm]
  have : x ∈ ⨆ j, M j := by
    refine (Submodule.span_le.2 ?_) hx
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.mem_iSup_of_mem (k i) (Submodule.subset_span ⟨i, ⟨hi, rfl⟩, rfl⟩)
  obtain ⟨y, hy, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp M x).1 this
  have := Sl2.zpow_zero (s := insert l y.support) (Y := fun j => y j - if j = l then x else 0) (fun w => ?_) l (Finset.mem_insert_self _ _)
  · simp only [if_true, sub_eq_zero] at this
    exact this ▸ hy l
  · simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_insert_self, if_true]
    rw [sub_eq_zero, ← h w, ← e, Finsupp.sum, map_sum]
    refine (Finset.sum_subset (Finset.subset_insert _ _) fun j _ hj => ?_).symm.trans (Finset.sum_congr rfl fun j _ => (hM j _ (hy j) w).symm)
    rw [Finsupp.not_mem_support_iff.1 hj, smul_zero]

/-- The same for a set of vectors that have weights. -/
theorem select_set {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : ℂˣ → V →ₗ[ℂ] V) {A : Set V}
    (hk : ∀ a ∈ A, ∃ k : ℤ, ∀ w, ρ w a = ((w ^ k : ℂˣ) : ℂ) • a) {l : ℤ} {x : V} (hx : x ∈ Submodule.span ℂ A)
    (h : ∀ w, ρ w x = ((w ^ l : ℂˣ) : ℂ) • x) : x ∈ Submodule.span ℂ {a ∈ A | ∀ w, ρ w a = ((w ^ l : ℂˣ) : ℂ) • a} := by
  classical
  choose! k hk using hk
  refine Submodule.span_mono ?_ (select ρ (f := id) hk (by simpa using hx) h)
  rintro _ ⟨a, ⟨ha, rfl⟩, rfl⟩
  exact ⟨ha, hk a ha⟩

theorem select_lw {S : Set (List Name)} {l : ℤ} {x : Alg} (hx : x ∈ Submodule.span ℂ (word '' S)) (h : LW l x) :
    x ∈ Submodule.span ℂ (word '' {L ∈ S | lws L = l}) :=
  select (fun w => (rotA (Sl2.dg w, 1)).toLinearMap) (fun L _ w => lw_word L w) hx h
theorem select_rw {S : Set (List Name)} {r : ℤ} {x : Alg} (hx : x ∈ Submodule.span ℂ (word '' S)) (h : RW r x) :
    x ∈ Submodule.span ℂ (word '' {L ∈ S | rws L = r}) :=
  select (fun w => (rotA (1, Sl2.dg w)).toLinearMap) (fun L _ w => rw_word L w) hx h

/-! ## The numbers in `Sorted` -/

/-- The contractions with two and three letters whose types satisfy `P`, `P'`. -/
def Cn (P : Ty → Ty → Prop) (P' : Ty → Ty → Ty → Prop) : Set Alg :=
  {y | (∃ s t, P s t ∧ y = two s t) ∨ ∃ s t u, P' s t u ∧ y = three s t u}

theorem cn_of_contr {N : ℕ} {r l : ℤ} : {y ∈ Contr N | RW r y ∧ LW l y} ⊆
    insert 0 (Cn (fun s t => s.Good ∧ t.Good ∧ s.wt + t.wt ≤ N ∧ s.rw + t.rw = r ∧ s.lw + t.lw = l)
      fun s t u => s.Good ∧ t.Good ∧ u.Good ∧ s.wt + t.wt + u.wt ≤ N ∧ s.rw + t.rw + u.rw = r ∧ s.lw + t.lw + u.lw = l) := by
  rintro y ⟨hy, hr, hl⟩
  by_cases y0 : y = 0
  · exact .inl y0
  rcases hy with ⟨s, t, hs, ht, w, rfl⟩ | ⟨s, t, u, hs, ht, hu, w, rfl⟩
  · exact .inr (.inl ⟨s, t, ⟨hs, ht, w, (rw_two s t).unique hr y0, (lw_two s t).unique hl y0⟩, rfl⟩)
  · exact .inr (.inr ⟨s, t, u, ⟨hs, ht, hu, w, (rw_three s t u).unique hr y0, (lw_three s t u).unique hl y0⟩, rfl⟩)

/-- **`Sorted` with numbers**, dotted weight. -/
theorem sorted_rw (so : Sorted) {N : ℕ} (hN : N ≤ 11) {r : ℤ} {x : Alg} (h : x ∈ Low N) (hr : RW r x) :
    x ∈ Submodule.span ℂ (Cn (fun s t => s.Good ∧ t.Good ∧ s.wt + t.wt ≤ N ∧ s.rw + t.rw = r)
      fun s t u => s.Good ∧ t.Good ∧ u.Good ∧ s.wt + t.wt + u.wt ≤ N ∧ s.rw + t.rw + u.rw = r) := by
  refine (Submodule.span_le.2 ?_) (so N hN r x h hr).1
  rintro y ⟨hy, hr⟩
  by_cases y0 : y = 0
  · rw [y0]; exact zero_mem _
  refine Submodule.subset_span ?_
  rcases hy with ⟨s, t, hs, ht, w, rfl⟩ | ⟨s, t, u, hs, ht, hu, w, rfl⟩
  · exact .inl ⟨s, t, ⟨hs, ht, w, (rw_two s t).unique hr y0⟩, rfl⟩
  · exact .inr ⟨s, t, u, ⟨hs, ht, hu, w, (rw_three s t u).unique hr y0⟩, rfl⟩

/-- **`Sorted` with numbers**, both weights. -/
theorem sorted_lw (so : Sorted) {N : ℕ} (hN : N ≤ 11) {r l : ℤ} {x : Alg} (h : x ∈ Low N) (hr : RW r x) (hl : LW l x) :
    x ∈ Submodule.span ℂ (Cn (fun s t => s.Good ∧ t.Good ∧ s.wt + t.wt ≤ N ∧ s.rw + t.rw = r ∧ s.lw + t.lw = l)
      fun s t u => s.Good ∧ t.Good ∧ u.Good ∧ s.wt + t.wt + u.wt ≤ N ∧ s.rw + t.rw + u.rw = r ∧ s.lw + t.lw + u.lw = l) := by
  have := Submodule.span_mono cn_of_contr ((so N hN r x h hr).2 l hl)
  rwa [Submodule.span_insert_zero] at this

/-- To show a linear statement for `x` it is enough to look at the contractions. -/
theorem cn_ind {P P'} {x : Alg} (h : x ∈ Submodule.span ℂ (Cn P P')) {M : Submodule ℂ Alg} (h₂ : ∀ s t, P s t → two s t ∈ M)
    (h₃ : ∀ s t u, P' s t u → three s t u ∈ M) : x ∈ M := by
  refine (Submodule.span_le.2 ?_) h
  rintro y (⟨s, t, h, rfl⟩ | ⟨s, t, u, h, rfl⟩)
  exacts [h₂ s t h, h₃ s t u h]

/-! ## All words -/

theorem poly_mem {M : Submodule ℂ Alg} {f : Spin →ₗ[ℂ] Alg} (t : Fin 4) (c : Fin 3) (h : ∀ a, f (Name.poly (t, c, a)) ∈ M) (p) : f p ∈ M := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    have e : MvPolynomial.monomial m r = r • Name.poly (t, c, fun α => m (.inl α), fun α => m (.inr α)) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type, MvPolynomial.smul_eq_C_mul]; rfl
    rw [e, map_smul]; exact M.smul_mem _ (h _)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq

/-- The words in all letters, good or not, span `Alg`. -/
theorem all_words (x : Alg) : x ∈ Submodule.span ℂ (word '' Set.univ) := by
  have le (l : Name) : l.letter ∈ Submodule.span ℂ (word '' Set.univ) := Submodule.subset_span ⟨[l], trivial, by simp [word]⟩
  refine alg_ind (C := fun x => x ∈ Submodule.span ℂ (word '' Set.univ)) (fun r => ?_)
    (fun c p => poly_mem (f := lamL c) 0 c (fun a => le (0, c, a)) p) (fun c p => poly_mem (f := lambL c) 1 c (fun a => le (1, c, a)) p)
    (fun c p => poly_mem (f := FfL c) 2 c (fun a => le (2, c, a)) p) (fun c p => poly_mem (f := FbarL c) 3 c (fun a => le (3, c, a)) p)
    (fun x y hx hy => ?_) (fun x y hx hy => add_mem hx hy) x
  · rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], trivial, by simp [word]⟩)
  · have := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨L, -, rfl⟩, _, ⟨L', -, rfl⟩, rfl⟩
    exact ⟨L ++ L', trivial, word_append L L'⟩

end Recon.Free
