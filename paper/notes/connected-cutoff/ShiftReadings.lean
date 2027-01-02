import Translation

/-! # Exact translation of compactly supported tests

The centered representatives have their unique discontinuity at the
antiperiodic cut.  On the support of either sample both effects disappear.
-/
namespace Paper.Reflection
open Filter
open scoped SchwartzMap Topology
noncomputable section
variable {N : ℕ+} {k : ℕ}

theorem centered_succ (x : ZMod N.val) :
    (x + 1).valMinAbs = x.valMinAbs + 1 - (if x.val = N.val/2 then (N.val : ℤ) else 0) := by
  have h := x.val_lt
  rw [ZMod.valMinAbs_def_pos,ZMod.valMinAbs_def_pos]
  by_cases hn : N.val = 1
  · have h' := (x+1).val_lt
    split_ifs <;> omega
  by_cases hl : x.val + (1 : ZMod N.val).val < N.val
  · rw [ZMod.val_add_of_lt hl]
    rw [ZMod.val_one'' hn] at *
    split_ifs <;> omega
  · rw [ZMod.val_add_of_le (le_of_not_gt hl)]
    rw [ZMod.val_one'' hn] at *
    split_ifs <;> omega

theorem opposite_val (N : ℕ+) (i : Fin 4) : (opposite N i).val = N.val/2 := by
  rw [opposite,ZMod.val_natCast,Nat.mod_eq_of_lt (by have := N.pos; omega)]

theorem position_shift (a : ℝ) (i : Fin 4) (x : Lattice N) (hx : x i ≠ opposite N i) :
    position a (x+unitStep i) = position a x + a • EuclideanSpace.single i 1 := by
  have h : (x i).val ≠ N.val/2 := fun e => hx (ZMod.val_injective _ (e.trans (opposite_val N i).symm))
  ext j
  by_cases he : j = i
  · subst j
    simp [position,unitStep,centered_succ,h,mul_add]
  · simp [position,unitStep,he]

theorem position_cut (a : ℝ) (i : Fin 4) (x : Lattice N) (hx : x i = opposite N i) :
    position a x i = a * ((N.val/2 : ℕ) : ℝ) ∧
    position a (x+unitStep i) i = a * (((N.val/2 : ℕ) : ℝ) + 1 - (N.val:ℝ)) := by
  have h : (x i).val = N.val/2 := hx ▸ opposite_val N i
  have h' : (x i).valMinAbs = ((N.val/2 : ℕ) : ℤ) := by
    rw [ZMod.valMinAbs_def_pos,h,if_pos le_rfl]
  change a * ((x i).valMinAbs : ℝ) = _ ∧ a * (((x+unitStep i : Lattice N) i).valMinAbs : ℝ) = _
  rw [Pi.add_apply,unitStep,Pi.single_eq_same,centered_succ,h',h,if_pos rfl]
  simp only [Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_natCast,and_self,eq_self]

variable (a β : ℝ) (w : SU2 → ℝ) (Z : Matrix Field Field ℂ) (l : Fin k → Field)
  (i : Fin 4) (F : (Fin k → Space) → ℂ)

theorem latticeCorrelation_step {R : ℝ} (ha : 0 < a)
    (hR : R + a < (N.val:ℝ) * a / 2)
    (hF : ∀ y, F y ≠ 0 → ∀ j, |y j i| ≤ R) :
    latticeCorrelation (N:=N) a β w Z l (fun y => F (y+a • (fun _ => EuclideanSpace.single i 1))) =
      latticeCorrelation (N:=N) a β w Z l F := by
  unfold latticeCorrelation
  refine Fintype.sum_equiv (Equiv.addRight (fun _ => unitStep i : Fin k → Lattice N)) _ _ ?_
  intro x
  simp only [Equiv.coe_addRight,Pi.add_apply]
  by_cases h : ∀ j, x j i ≠ opposite N i
  · have he : (fun j => position a (x j + unitStep i)) =
        (fun j => position a (x j)) + a • (fun _ => EuclideanSpace.single i 1) :=
      funext fun j => position_shift a i (x j) (h j)
    rw [he,expectation_shift i β w Z l x h]
  push Not at h
  obtain ⟨j,h⟩ := h
  obtain ⟨e,e'⟩ := position_cut a i (x j) h
  have hu : 2 * (((N.val/2 : ℕ) : ℝ)) ≤ (N.val:ℝ) := by exact_mod_cast (show 2*(N.val/2) ≤ N.val by omega)
  have hl : (N.val:ℝ) ≤ 2 * (((N.val/2 : ℕ) : ℝ)) + 1 := by exact_mod_cast (show N.val ≤ 2*(N.val/2) + 1 by omega)
  have hz : F ((fun j => position a (x j)) + a • (fun _ => EuclideanSpace.single i 1)) = 0 := by
    by_contra h'
    have hf := (abs_le.mp (hF _ h' j)).2
    simp only [Pi.add_apply,Pi.smul_apply,PiLp.add_apply,PiLp.smul_apply,
      EuclideanSpace.single,PiLp.single_apply,if_true,smul_eq_mul,mul_one,e] at hf
    nlinarith [mul_le_mul_of_nonneg_left hl ha.le]
  have hz' : F (fun j => position a (x j + unitStep i)) = 0 := by
    by_contra h'
    have hf := (abs_le.mp (hF _ h' j)).1
    dsimp only at hf
    rw [e'] at hf
    nlinarith [mul_le_mul_of_nonneg_left hu ha.le]
  simp only [hz,hz',mul_zero,zero_mul]

theorem latticeCorrelation_steps {R t : ℝ} (ha : 0 < a)
    (hR : R + t + a < (N.val:ℝ) * a / 2)
    (hF : ∀ y, F y ≠ 0 → ∀ j, |y j i| ≤ R) (n : ℕ) (hn : n * a ≤ t) :
    latticeCorrelation (N:=N) a β w Z l (fun y => F (y+t • (fun _ => EuclideanSpace.single i 1))) =
      latticeCorrelation (N:=N) a β w Z l
        (fun y => F (y+(t-n*a) • (fun _ => EuclideanSpace.single i 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hn ⊢
    rw [ih (by linarith)]
    let u : Fin k → Space := fun _ => EuclideanSpace.single i 1
    let s := t-((n:ℝ)+1)*a
    have hs : 0 ≤ s := sub_nonneg.mpr hn
    have ht : s ≤ t := sub_le_self _ (by positivity)
    have hv : ∀ y, F (y + s • u) ≠ 0 → ∀ j, |y j i| ≤ R + t := by
      intro y hy j
      have e := hF _ hy j
      simp [u] at e
      rw [abs_le] at e ⊢
      constructor <;> linarith
    have e := latticeCorrelation_step a β w Z l i (fun y => F (y + s • u)) ha hR hv
    change latticeCorrelation (N:=N) a β w Z l (fun y => F (y + a • u + s • u)) = _ at e
    simp_rw [add_assoc,← add_smul,show a+s = t - (n:ℝ)*a by unfold s; ring] at e
    exact e

end
end Paper.Reflection
