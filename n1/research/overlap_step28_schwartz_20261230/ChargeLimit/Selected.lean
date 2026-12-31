import ChargeLimit.WardForm

/-! Remove the repeated and reversed index pairs. This is a
reduction of the *inserted* field, independent of the bra tests. -/
noncomputable section
open Paper
namespace ChargeLimit.Physical

def BasicLabel : Paper.Field → Prop
  | .bilinear _ => True
  | .strength ρ σ _ => ρ < σ

def Selected : Slot → Prop
  | .div α => α = 0 ∨ α = 2
  | .single α _ => α = 0
  | .mixed α β l | .pure α β l => α = 0 ∧ β = 0 ∧ BasicLabel l

namespace Moment
variable {T : QuantumTheory}

lemma skew_zero (F : Paper.Field → Op T)
    (h : ∀ i j k, F (.strength i j k) = -F (.strength j i k))
    (hz : ∀ l, BasicLabel l → F l = 0) (l : Paper.Field) : F l = 0 := by
  cases l with
  | bilinear b => exact hz _ trivial
  | strength i j k =>
    rcases lt_trichotomy i j with hl|hl|hl
    · exact hz _ hl
    · subst j
      have he : (2:ℂ) • F (.strength i i k) = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp (h i i k)
      exact (smul_eq_zero.mp he).resolve_left (by norm_num)
    · rw [h,hz (.strength j i k) hl,neg_zero]

lemma skew_field (W : IsWightman T) (i j k : Fin 4) (f : Test) :
    T.field (.strength i j k) f = -T.field (.strength j i k) f :=
  LinearMap.ext (W.antisymmetric i j k f)

lemma skew_nested (W : IsWightman T) (J K : ℕ → Op T) (n : ℕ) (i j k : Fin 4)
    (f : Test) :
    doubleAt J K n (.strength i j k) f = -doubleAt J K n (.strength j i k) f := by
  have he (A B : Op T) (s : ℂ) : δ A (-B) s = -δ A B s := by
    have hz : δ A 0 s = 0 := by simp [δ]
    simpa only [hz,zero_sub] using δ_sub A 0 B s
  rw [doubleAt,doubleAt,skew_field W i j,twice,twice,he,he,he,he,neg_add]
  rfl

lemma skew_drift (W : IsWightman T) (s : Fin 4 → ℂ) (i j k : Fin 4)
    (f : Test) :
    driftField T s (.strength i j k) f = -driftField T s (.strength j i k) f := by
  simp only [driftField,skew_field W i j,smul_neg,Finset.sum_neg_distrib]

theorem mixed_labels (W : IsWightman T) (n : ℕ) (f : Test) (z y w t : ℂ)
    (h : ∀ l, BasicLabel l → operator n f z y w t (.mixed 0 0 l) T = 0)
    (l : Paper.Field) : operator n f z y w t (.mixed 0 0 l) T = 0 := by
  refine skew_zero (fun l => operator n f z y w t (.mixed 0 0 l) T) ?_ h l
  intro i j k
  simp only [operator,Pi.sub_apply,Pi.smul_apply,skew_nested W _ _ _ i j,skew_drift W _ i j,
    smul_neg]
  abel

theorem pure_labels (W : IsWightman T) (n : ℕ) (f : Test) (z y w t : ℂ)
    (h : ∀ l, BasicLabel l → operator n f z y w t (.pure 0 0 l) T = 0)
    (l : Paper.Field) : operator n f z y w t (.pure 0 0 l) T = 0 :=
  skew_zero (fun l => operator n f z y w t (.pure 0 0 l) T)
    (fun i j k => skew_nested W _ _ _ i j k f) h l

end Moment
end ChargeLimit.Physical
