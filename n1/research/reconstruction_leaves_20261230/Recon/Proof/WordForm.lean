import Recon.Stmt.Fibres

/-! # The word map with fixed labels is multilinear in the test functions, and bounded by a product of seminorms -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology GoT.LineDeriv
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon
namespace WordF

/-- A seminorm of the conjugate function. -/
theorem semi_cj (S : Finset (ℕ × ℕ)) (f : Test) :
    S.sup (schwartzSeminormFamily ℂ E4 ℂ) (Deriv.cj f) ≤ S.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
  refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun i hi => ?_
  refine le_trans ?_ (Seminorm.le_finset_sup_apply hi)
  refine SchwartzMap.seminorm_le_bound ℂ _ _ _ (apply_nonneg _ _) fun x => ?_
  have e : ‖iteratedFDeriv ℝ i.2 (Deriv.cj f) x‖ = ‖iteratedFDeriv ℝ i.2 f x‖ :=
    Complex.conjLIE.norm_iteratedFDeriv_comp_left f x i.2
  rw [e]
  exact SchwartzMap.le_seminorm ℂ i.1 i.2 f x

/-- Changing one letter of a word. -/
theorem ofFn_update {α : Type*} {n : ℕ} [DecidableEq (Fin n)] (p : Fin n → α) (i : Fin n) (v : α) :
    List.ofFn (Function.update p i v) = (List.ofFn p).set i v := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  rw [List.getElem_ofFn, List.getElem_set, List.getElem_ofFn, Function.update_apply]
  simp only [Fin.ext_iff, eq_comm]

theorem ofFn_letter {L : Type*} {n : ℕ} [DecidableEq (Fin n)] (V : Fin n → L) (h : Fin n → Test) (i : Fin n) (f : Test) :
    (List.ofFn fun j => (V j, Function.update h i f j)) = (List.ofFn fun j => (V j, h j)).set i (V i, f) := by
  rw [← ofFn_update]
  congr 1
  funext j
  by_cases e : j = i
  · subst e; simp
  · simp [e]

variable {T : Theory} {ν : Values T} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : Combo T →ₗ[ℂ] H}

theorem pair_single (Y : Combo T) (l : List (T.L × Test)) (c : ℂ) :
    pair ν Y (Finsupp.single l c) = Y.sum fun l' c' => conj c' * c * ν (adj T l' ++ l) := by
  rw [pair, Finsupp.sum_single_index]
  simp

/-- Linear relations between words can be read from `ν`. -/
theorem read_rel (hr : Reads ν r) {l l₁ l₂ : List (T.L × Test)} {a b : ℂ}
    (h : ∀ k, ν (k ++ l) = a * ν (k ++ l₁) + b * ν (k ++ l₂)) :
    r (Finsupp.single l 1) = a • r (Finsupp.single l₁ 1) + b • r (Finsupp.single l₂ 1) := by
  have d : Dense (LinearMap.range r : Set H) := by rw [LinearMap.range_coe]; exact hr.1
  refine d.eq_of_inner_right (𝕜 := ℂ) fun ⟨_, Y, e⟩ => ?_
  subst e
  rw [inner_add_right, inner_smul_right, inner_smul_right, hr.2, hr.2, hr.2]
  simp only [pair_single, h, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem prod_ofFn (S : Finset (ℕ × ℕ)) {n : ℕ} (V : Fin n → T.L) (h : Fin n → Test) :
    ((List.ofFn fun i => (V i, h i)).map fun p => S.sup (schwartzSeminormFamily ℂ E4 ℂ) p.2).prod =
      ∏ i, S.sup (schwartzSeminormFamily ℂ E4 ℂ) (h i) := by
  rw [List.map_ofFn, List.prod_ofFn]; rfl

theorem prod_adj (S : Finset (ℕ × ℕ)) (l : List (T.L × Test)) :
    ((adj T l).map fun p => S.sup (schwartzSeminormFamily ℂ E4 ℂ) p.2).prod ≤ (l.map fun p => S.sup (schwartzSeminormFamily ℂ E4 ℂ) p.2).prod := by
  rw [adj, List.map_reverse, List.prod_reverse, List.map_map]
  refine List.prod_map_le_prod_map₀ _ _ (fun _ _ => apply_nonneg _ _) fun p _ => semi_cj S p.2

/-- The square of the norm of a word. -/
theorem norm_word (hr : Reads ν r) (l : List (T.L × Test)) : ‖r (Finsupp.single l 1)‖ ^ 2 ≤ ‖ν (adj T l ++ l)‖ := by
  have := hr.2 (Finsupp.single l 1) (Finsupp.single l 1)
  rw [pair_single, Finsupp.sum_single_index (by simp), inner_self_eq_norm_sq_to_K] at this
  rw [show ν (adj T l ++ l) = _ from (by simpa using this.symm : ν (adj T l ++ l) = ((‖r (Finsupp.single l 1)‖ : ℝ) : ℂ) ^ 2)]
  rw [norm_pow, norm_real, norm_norm]

end WordF

open WordF

theorem wordForm {T : Theory} {K m} {ν : Values T} (reg : Regular T K m ν) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : Combo T →ₗ[ℂ] H} (hr : Reads ν r) {n : ℕ} (V : Fin n → T.L) :
    ∃ (J : MultilinearMap ℂ (fun _ : Fin n => Test) H) (C : ℝ) (S : Finset (ℕ × ℕ)), 0 ≤ C ∧
      (∀ h, J h = r (Finsupp.single (List.ofFn fun i => (V i, h i)) 1)) ∧
      ∀ h, ‖J h‖ ≤ C * ∏ i, S.sup (schwartzSeminormFamily ℂ E4 ℂ) (h i) := by
  let J : MultilinearMap ℂ (fun _ : Fin n => Test) H :=
    { toFun := fun h => r (Finsupp.single (List.ofFn fun i => (V i, h i)) 1)
      map_update_add' := fun h i f g => by
        have hi : (i : ℕ) < (List.ofFn fun j => (V j, h j)).length := by simp
        simp only [ofFn_letter, List.set_eq_take_append_cons_drop, hi, if_true]
        generalize (List.ofFn fun j => (V j, h j)).take i = l, (List.ofFn fun j => (V j, h j)).drop (i + 1) = l'
        have := read_rel hr (l := l ++ (V i, f + g) :: l') (l₁ := l ++ (V i, f) :: l') (l₂ := l ++ (V i, g) :: l') (a := 1) (b := 1) fun k => by
          simp only [← List.append_assoc, reg.add_test, one_mul]
        rwa [one_smul, one_smul] at this
      map_update_smul' := fun h i c f => by
        have hi : (i : ℕ) < (List.ofFn fun j => (V j, h j)).length := by simp
        simp only [ofFn_letter, List.set_eq_take_append_cons_drop, hi, if_true]
        generalize (List.ofFn fun j => (V j, h j)).take i = l, (List.ofFn fun j => (V j, h j)).drop (i + 1) = l'
        have := read_rel hr (l := l ++ (V i, c • f) :: l') (l₁ := l ++ (V i, f) :: l') (l₂ := []) (a := c) (b := 0) fun k => by
          simp only [← List.append_assoc, reg.smul_test, zero_mul, add_zero]
        rwa [zero_smul, add_zero] at this }
  let L : List T.L := (List.ofFn fun i => T.star (V i)).reverse ++ List.ofFn V
  refine ⟨J, √|K L|, m L, Real.sqrt_nonneg _, fun h => rfl, fun h => ?_⟩
  change ‖r (Finsupp.single (List.ofFn fun i => (V i, h i)) 1)‖ ≤ _
  set l := List.ofFn fun i => (V i, h i) with hl
  have e : (adj T l ++ l).map Prod.fst = L := by
    simp only [L, hl, adj, List.map_append, List.map_reverse, List.map_ofFn]; rfl
  have b := (norm_word hr l).trans (reg.bound _)
  rw [e, List.map_append, List.prod_append, prod_ofFn] at b
  have q := prod_adj (T := T) (m L) l
  rw [prod_ofFn] at q
  have P0 : 0 ≤ ∏ i, (m L).sup (schwartzSeminormFamily ℂ E4 ℂ) (h i) := Finset.prod_nonneg fun _ _ => apply_nonneg _ _
  have A0 : 0 ≤ ((adj T l).map fun p => (m L).sup (schwartzSeminormFamily ℂ E4 ℂ) p.2).prod :=
    List.prod_nonneg fun x hx => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact apply_nonneg _ _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _), pow_two (∏ i, (m L).sup (schwartzSeminormFamily ℂ E4 ℂ) (h i))]
  refine b.trans ?_
  calc _ ≤ |K L| * _ := mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg A0 P0)
    _ ≤ _ := by gcongr

end Recon
