import Board.Words

/-!
# From the scalar of the notes to the mean value

`R.corr` subtracts the mean value from each field, the words of the notes subtract a scalar `z`. If every part of a word is at most a product of
factors `b`, one for each field, then the correlation function is at most the product of the factors `2 b` (`corr_le_prod`).
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01

noncomputable section
namespace Board

variable {tr : Trajectory}

theorem prod_nonneg' {ι : Type*} {b : ι → ℝ} {w : List ι} (h : ∀ p ∈ w, 0 ≤ b p) : 0 ≤ (w.map b).prod :=
  List.prod_nonneg fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact h p hp

/-- Expansion of a product of centered fields, with one factor for each field. -/
theorem centre {n : ℕ} [NeZero n] (β m : ℝ) {ι : Type*} {A : ι → Config n → Obs n} (hA : ∀ p, A p ∈ Compact.Good n) (e : ι → ℂ) (b : ι → ℝ) :
    ∀ (l u : List ι) (c : ℝ), 0 ≤ c → (∀ s, s.Sublist l → ‖expect β m ((u ++ s).map A).prod‖ ≤ c * (s.map b).prod) → (∀ p ∈ l, ‖e p‖ ≤ b p) →
      ‖expect β m ((u.map A).prod * (l.map fun p => A p - e p • (1 : Config n → Obs n)).prod)‖ ≤ c * (l.map fun p => 2 * b p).prod := by
  intro l
  induction l with
  | nil =>
    intro u c _ h _
    simpa using h [] (List.Sublist.refl _)
  | cons p t ih =>
    intro u c hc h he
    have hb : ∀ q ∈ p :: t, 0 ≤ b q := fun q hq => (norm_nonneg _).trans (he q hq)
    have hp := hb p List.mem_cons_self
    have h1 := ih (u ++ [p]) (c * b p) (mul_nonneg hc hp) (fun s hs => by simpa [mul_assoc] using h (p :: s) (hs.cons₂ p)) fun q hq => he q (List.mem_cons_of_mem _ hq)
    have h2 := ih u c hc (fun s hs => h s (hs.cons p)) fun q hq => he q (List.mem_cons_of_mem _ hq)
    set S := (t.map fun p => A p - e p • (1 : Config n → Obs n)).prod with hS
    have gS : S ∈ Compact.Good n := good_list _ fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      exact (Compact.Good n).sub_mem (hA q) ((Compact.Good n).smul_mem _ (good_const 1))
    have gu : ∀ v : List ι, (v.map A).prod ∈ Compact.Good n := fun v => good_list _ fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact hA q
    have e1 : (u.map A).prod * ((p :: t).map fun p => A p - e p • (1 : Config n → Obs n)).prod =
        ((u ++ [p]).map A).prod * S - e p • ((u.map A).prod * S) := by
      rw [List.map_cons, List.prod_cons, ← hS, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc]
    rw [e1, expect_sub β m (good_mul (gu _) gS) (good_mul (gu _) gS)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, List.map_cons, List.prod_cons]
    have h3 : ‖e p‖ * ‖expect β m ((u.map A).prod * S)‖ ≤ b p * (c * (t.map fun p => 2 * b p).prod) :=
      mul_le_mul (he p List.mem_cons_self) h2 (norm_nonneg _) hp
    calc _ ≤ _ := add_le_add h1 h3
      _ = _ := by ring

/-- The correlation function of a list of fields. -/
def corrW (R : Renormalization tr) (i N : ℕ) (w : Word) : ℂ := val (fun _ V f => R.corr i N V f) w

theorem ofFn_map {α β : Type*} (F : α → β) (w : List α) : (List.ofFn fun j => F (w.get j)) = w.map F := by
  conv_rhs => rw [← List.ofFn_get w]
  rw [List.map_ofFn]; rfl

theorem corrW_eq (R : Renormalization tr) (i N : ℕ) (w : Word) :
    corrW R i N w = expect (tr.β i N) (tr.m i N) fun U => (w.map fun p => R.field i N p.1 p.2 U).prod :=
  congrArg (expect (tr.β i N) (tr.m i N)) (funext fun U => congrArg List.prod (ofFn_map (fun p : Mark => R.field i N p.1 p.2 U) w))

theorem corr_le_prod (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ) {ι : Type*} (σ : ι → Mark) (b : ι → ℝ) (w : List ι)
    (hb : ∀ p ∈ w, 0 ≤ b p) (h : ∀ s : List ι, s.Sublist w → ‖wordVal R z i N (s.map σ)‖ ≤ (s.map b).prod) :
    ‖corrW R i N (w.map σ)‖ ≤ (w.map fun p => 2 * b p).prod := by
  by_cases hv : vac tr i N = 0
  · have : corrW R i N (w.map σ) = 0 := by
      rw [corrW_eq]
      unfold expect
      rw [show denominator (n := tr.size i N) (tr.β i N) (tr.m i N) = 0 from hv, div_zero]
    rw [this, norm_zero]; exact prod_nonneg' fun p hp => mul_nonneg zero_le_two (hb p hp)
  let A : ι → Config (tr.size i N) → Obs (tr.size i N) := fun p => R.smear i N (σ p).1 (σ p).2 - z i N (σ p).1 (σ p).2 • 1
  have hA : ∀ p, A p ∈ Compact.Good _ := fun p =>
    (Compact.Good _).sub_mem (good_smear R i N _ _) ((Compact.Good _).smul_mem _ (good_const 1))
  let μ : ι → ℂ := fun p => expect (tr.β i N) (tr.m i N) (R.smear i N (σ p).1 (σ p).2)
  have hw : ∀ w : List ι, wordVal R z i N (w.map σ) = expect (tr.β i N) (tr.m i N) (w.map A).prod := fun w => by
    unfold wordVal
    congr 1
    funext U
    unfold wordObs
    rw [List.map_map]
    induction w with
    | nil => rfl
    | cons p w ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, Pi.mul_apply]
      simp only [A, comp_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]
  have h1 : expect (tr.β i N) (tr.m i N) (1 : Config (tr.size i N) → Obs (tr.size i N)) = 1 := by
    have : wordVal R z i N [] = vac tr i N / vac tr i N := by
      unfold wordVal expect wordObs vac
      simp only [List.map_nil, List.prod_nil, berezin_one]
      rfl
    rw [div_self hv, show ([] : Word) = ([] : List ι).map σ from rfl, hw] at this
    simpa using this
  have he : ∀ p, μ p - z i N (σ p).1 (σ p).2 = wordVal R z i N ([p].map σ) := fun p => by
    rw [hw, List.map_singleton, List.prod_singleton]
    refine ((expect_sub (tr.β i N) (tr.m i N) (good_smear R i N (σ p).1 (σ p).2) (good_const 1) (z i N (σ p).1 (σ p).2)).trans ?_).symm
    refine (congrArg (fun t => expect (tr.β i N) (tr.m i N) (R.smear i N (σ p).1 (σ p).2) - z i N (σ p).1 (σ p).2 * t) h1).trans ?_
    rw [mul_one]
  have hc : corrW R i N (w.map σ) = expect (tr.β i N) (tr.m i N)
      ((([] : List ι).map A).prod * (w.map fun p => A p - (μ p - z i N (σ p).1 (σ p).2) • 1).prod) := by
    rw [corrW_eq]
    refine congrArg _ (funext fun U => ?_)
    rw [List.map_nil, List.prod_nil, one_mul, List.map_map]
    induction w with
    | nil => rfl
    | cons p w ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Pi.mul_apply,
        ← ih (fun q hq => hb q (List.mem_cons_of_mem _ hq)) fun s hs => h s (hs.cons p)]
      congr 1
      simp only [Renormalization.field, comp, A, μ, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one, sub_smul]
      abel
  rw [hc]
  have := centre (tr.β i N) (tr.m i N) hA (fun p => μ p - z i N (σ p).1 (σ p).2) b w [] 1 zero_le_one
    (fun s hs => by rw [List.nil_append, ← hw, one_mul]; exact h s hs)
    (fun p hp => by beta_reduce; rw [he]; simpa using h _ (List.singleton_sublist.2 hp))
  rwa [one_mul] at this

/-- A test function times a number. -/
def scaleM (c : Mark → ℂ) (p : Mark) : Mark := (p.1, c p • p.2)

theorem wordVal_scale (R : Renormalization tr) {z : ℕ → ℕ → Label → Test → ℂ} {i N : ℕ} (hz : ∀ V, IsLinearMap ℂ (z i N V)) (c : Mark → ℂ) (w : Word) :
    wordVal R z i N (w.map (scaleM c)) = (w.map c).prod * wordVal R z i N w := by
  unfold wordVal
  rw [← expect_smul]
  congr 1
  funext U
  unfold wordObs
  rw [List.map_map, Pi.smul_apply]
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, ← smul_mul_smul_comm]
    congr 1
    simp only [comp_apply, scaleM]
    rw [smear_smul_right, (hz p.1).map_smul, smul_eq_mul, map_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Pi.smul_apply, ← smul_sub]

theorem corrW_scale (R : Renormalization tr) (i N : ℕ) (c : Mark → ℂ) (w : Word) :
    corrW R i N (w.map (scaleM c)) = (w.map c).prod * corrW R i N w := by
  rw [corrW_eq, corrW_eq, ← expect_smul]
  refine congrArg _ (funext fun U => ?_)
  rw [List.map_map, Pi.smul_apply]
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, ← smul_mul_smul_comm]
    congr 1
    simp only [comp_apply, scaleM]
    rw [field_smul_right]; rfl

end Board
