import OriginalActualCompleteThreeListPrice948

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
open scoped BigOperators Matrix
namespace OriginalActualCompletePathMatrix948
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The identity term of the native Neumann expansion has exactly one
zero-length occurrence on each diagonal and no off-diagonal occurrence. -/
noncomputable def unitPath : PathMatrix n n where
  Path i j := if i=j then Unit else PEmpty
  finite i j := by
    split <;> infer_instance
  coef _ _ _ := 1
  weight _ _ _ := 1
  weight_nonneg _ _ _ := zero_le_one

omit [Fintype n] in
theorem unitPath_signed : signed (unitPath : PathMatrix n n) = 1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [signed, unitPath, Matrix.one_apply]
  · simp [signed, unitPath, Matrix.one_apply, h]

omit [Fintype n] in
theorem unitPath_absPrice : absPrice (unitPath : PathMatrix n n) = 1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [absPrice, unitPath, Matrix.one_apply]
  · simp [absPrice, unitPath, Matrix.one_apply, h]

theorem unitPathBoth : PathBoth (unitPath : PathMatrix n n) 1 := by
  constructor
  · intro i
    rw [unitPath_absPrice]
    simp [Matrix.one_apply]
  · intro j
    rw [absPrice_transposePath, unitPath_absPrice, Matrix.transpose_one]
    simp [Matrix.one_apply]

/-- Native ordered powers, preserving every literal intermediate site
and every individual constituent path occurrence. -/
noncomputable def powPath (E : PathMatrix n n) : ℕ → PathMatrix n n
  | 0 => unitPath
  | k+1 => mulPath E (powPath E k)

/-- Original Neumann truncation: all true powers are separate source
branches, even if signed matrix entries cancel. -/
noncomputable def neumannPath (E : PathMatrix n n) : ℕ → PathMatrix n n
  | 0 => unitPath
  | k+1 => addPath unitPath (mulPath E (neumannPath E k))

theorem powPath_signed (E : PathMatrix n n) (k : ℕ) :
    signed (powPath E k) = (signed E)^k := by
  induction k with
  | zero => simp [powPath, unitPath_signed]
  | succ k ih => simp [powPath, signed_mulPath, ih, pow_succ']

theorem neumannPath_residual (E : PathMatrix n n) (k : ℕ) :
    (1-signed E)*signed (neumannPath E k) = 1-(signed E)^(k+1) := by
  induction k with
  | zero => simp [neumannPath, unitPath_signed]
  | succ k ih =>
    rw [neumannPath, signed_addPath, unitPath_signed, signed_mulPath, Matrix.mul_add]
    have hh : (1-signed E) * signed E * signed (neumannPath E k) =
        signed E * ((1-signed E)*signed (neumannPath E k)) := by
      noncomm_ring
    rw [← Matrix.mul_assoc, hh, ih, Matrix.mul_one]
    calc
      _ = 1-signed E * (signed E)^(k+1) := by noncomm_ring
      _ = _ := by rw [← pow_succ']

theorem powPathBoth (E : PathMatrix n n) (q : ℝ) (hq : 0 ≤ q)
    (hE : PathBoth E q) (k : ℕ) : PathBoth (powPath E k) (q^k) := by
  induction k with
  | zero => simpa [powPath] using (unitPathBoth : PathBoth (unitPath : PathMatrix n n) 1)
  | succ k ih =>
    rw [powPath, pow_succ']
    exact pathBoth_mul E _ q (q^k) hq (pow_nonneg hq _) hE ih

theorem neumannPathBoth (E : PathMatrix n n) (q : ℝ) (hq : 0 ≤ q) (hql : q < 1)
    (hE : PathBoth E q) (k : ℕ) : PathBoth (neumannPath E k) (1/(1-q)) := by
  have h : 0 < 1-q := by linarith
  have hd : 0 ≤ 1/(1-q) := (div_nonneg zero_le_one h.le)
  induction k with
  | zero =>
    have hm : (1:ℝ) ≤ 1/(1-q) := by
      apply (le_div_iff₀ h).2
      nlinarith
    have hu := (unitPathBoth : PathBoth (unitPath : PathMatrix n n) 1)
    exact ⟨fun i => le_trans (hu.1 i) hm, fun i => le_trans (hu.2 i) hm⟩
  | succ k ih =>
    have hm := pathBoth_mul E _ q (1/(1-q)) hq hd hE ih
    have ha := pathBoth_add unitPath _ 1 (q*(1/(1-q))) unitPathBoth hm
    have he : 1+q*(1/(1-q)) = 1/(1-q) := by
      field_simp [h.ne']
    rw [he] at ha
    exact ha

end OriginalActualCompletePathMatrix948
#print axioms OriginalActualCompletePathMatrix948.unitPath_signed
#print axioms OriginalActualCompletePathMatrix948.unitPath_absPrice
#print axioms OriginalActualCompletePathMatrix948.powPath_signed
#print axioms OriginalActualCompletePathMatrix948.neumannPath_residual
#print axioms OriginalActualCompletePathMatrix948.powPathBoth
#print axioms OriginalActualCompletePathMatrix948.neumannPathBoth
