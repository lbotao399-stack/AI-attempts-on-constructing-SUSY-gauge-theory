import XuGap.Sprint27Birth

/-! # A tag-first table with arbitrary dependent residual coefficients -/
noncomputable section
namespace XuGap.Sprint27
open ExteriorAlgebra

variable {T V W : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

def tensorWord (p : Grass T) (q : Grass V) : Grass (T × V) :=
  map (LinearMap.inl ℂ T V) p * map (LinearMap.inr ℂ T V) q

theorem cut_tensor (d : Module.Dual ℂ T) (p : Grass T) (q : Grass V) :
    cut (d.comp (fstTag T V)) (tensorWord p q) = tensorWord (cut d p) q := by
  have h : (d.comp (fstTag T V)).comp (LinearMap.inr ℂ T V) = 0 := by
    apply LinearMap.ext
    intro v
    exact map_zero d
  induction p using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [tensorWord, AlgHom.commutes, ← Algebra.smul_def, map_smul, cut_map, h]
    simp [tensorWord, cut]
  | add x y hx hy =>
    simp only [tensorWord, map_add, add_mul] at hx hy ⊢
    rw [hx, hy]
  | ι_mul p u ih =>
    change cut _ (tensorWord (ι ℂ u * p) q) = tensorWord (cut d (ι ℂ u * p)) q
    rw [tensorWord, map_mul (map _), map_apply_ι, mul_assoc, cut_letter]
    unfold tensorWord at ih
    rw [ih, cut_letter, tensorWord, map_sub, map_smul, map_mul (map _), map_apply_ι, sub_mul,
      smul_mul_assoc, mul_assoc]
    rfl

theorem project_scalar (p : Grass T) :
    map (0 : T →ₗ[ℂ] V) p = algebraMap ℂ (Grass V) (algebraMapInv p) := by
  induction p using ExteriorAlgebra.induction with
  | algebraMap => simp
  | ι u => simp [algebraMapInv]
  | add _ _ ha hb => rw [map_add, ha, hb, map_add, map_add]
  | mul _ _ ha hb => rw [map_mul, ha, hb, map_mul, map_mul]

theorem extract_tensor (J : List (Module.Dual ℂ T)) (p : Grass T) (q : Grass V) :
    extract J (tensorWord p q) = coeff J p • q := by
  have e : tagCuts J (tensorWord p q) = tensorWord (cuts J p) q := by
    induction J generalizing p with
    | nil => rfl
    | cons d J ih =>
      change tagCuts J (cut (d.comp (fstTag T V)) (tensorWord p q)) =
        tensorWord (cuts J (cut d p)) q
      rw [cut_tensor, ih]
  have h : (LinearMap.snd ℂ T V).comp (LinearMap.inl ℂ T V) = 0 := rfl
  have g : (LinearMap.snd ℂ T V).comp (LinearMap.inr ℂ T V) = LinearMap.id := rfl
  rw [extract, e, tensorWord, map_mul, ← AlgHom.comp_apply, map_comp_map, h, project_scalar,
    ← AlgHom.comp_apply (map (LinearMap.snd ℂ T V)), map_comp_map, g, map_id,
    AlgHom.id_apply, ← Algebra.smul_def]
  rfl

/- A tag word can carry a complete polynomial, including all mixed terms. -/
variable {I : Type} [LinearOrder I] [Fintype I]

def table (f : List I → Grass V) : Grass ((I → ℂ) × V) :=
  ∑ s : Finset I, tensorWord (word (s.sort (· ≤ ·))) (f (s.sort (· ≤ ·)))

theorem extract_table (f : List I → Grass V) (s : Finset I) :
    extract ((s.sort (· ≤ ·)).map coord) (table f) = f (s.sort (· ≤ ·)) := by
  unfold table extract tagCuts
  rw [map_sum, map_sum]
  change ∑ t : Finset I, extract ((s.sort (· ≤ ·)).map coord)
    (tensorWord (word (t.sort (· ≤ ·))) (f (t.sort (· ≤ ·)))) = _
  refine Finset.sum_eq_single s ?_ ?_ |>.trans ?_
  · intro t _ h
    have hn : s.sort (· ≤ ·) ≠ t.sort (· ≤ ·) := by
      intro e
      exact h (by simpa using congrArg List.toFinset e.symm)
    rw [extract_tensor, coeff_word _ _ s.sort_sorted_lt t.sort_sorted_lt, if_neg hn, zero_smul]
  · simp
  · rw [extract_tensor, coeff_word _ _ s.sort_sorted_lt s.sort_sorted_lt, if_pos rfl, one_smul]

theorem table_reset (f : List I → Grass V) (s : Finset I)
    (L : List (PairData V)) (B : V →ₗ[ℂ] W) :
    extract ((s.sort (· ≤ ·)).map coord) (reset L B (table f)) =
      map B (contact (inverseList L) * f (s.sort (· ≤ ·))) := by
  rw [move_tags, extract_table]

theorem table_return (f : List I → Grass V) (s : Finset I)
    (L : List (PairData V)) (B : V →ₗ[ℂ] W) :
    coeff [] (extract ((s.sort (· ≤ ·)).map coord) (reset L B (table f))) =
      coeff [] (f (s.sort (· ≤ ·))) := by
  rw [table_reset]
  change algebraMapInv (map B _) = _
  rw [empty_map, map_mul, empty_contact, one_mul]
  rfl

end XuGap.Sprint27
end

#print axioms XuGap.Sprint27.cut_tensor
#print axioms XuGap.Sprint27.project_scalar
#print axioms XuGap.Sprint27.extract_tensor
#print axioms XuGap.Sprint27.extract_table
#print axioms XuGap.Sprint27.table_reset
#print axioms XuGap.Sprint27.table_return
