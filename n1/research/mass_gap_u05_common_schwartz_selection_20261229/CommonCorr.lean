import XuGap.CommonFields
import XuGap.CommonProducts

/-! # Separate linearity in a label and subtraction in a Schwartz variable -/

noncomputable section
open LatticeGap GoT Function XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.CommonOS

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)
    {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (j : Fin k)

def factors (l : Fin k) := R.field i N (V l) (f l)

theorem factors_expansion (l : Fin k) : Expansion (factors R i N V f l) :=
  field_expansion R i N (V l) (f l)

theorem corr_label (v : Label) :
    R.corr i N (update V j v) f = insertRead (tr.β i N) (tr.m i N) (factors R i N V f)
      j (R.field i N v (f j)) := by
  have he : factors R i N (update V j v) f =
      update (factors R i N V f) j (R.field i N v (f j)) := by
    funext l
    by_cases h : l = j
    · subst l
      rw [update_self]
      simp only [factors,update_self]
    · simp only [factors,update_of_ne h]
  rw [insertRead,← he]
  rfl

theorem corr_test (g : Test) :
    R.corr i N V (update f j g) = insertRead (tr.β i N) (tr.m i N) (factors R i N V f)
      j (R.field i N (V j) g) := by
  have he : factors R i N V (update f j g) =
      update (factors R i N V f) j (R.field i N (V j) g) := by
    funext l
    by_cases h : l = j
    · subst l
      rw [update_self]
      simp only [factors,update_self]
    · simp only [factors,update_of_ne h]
  rw [insertRead,← he]
  rfl

theorem corr_add (v w : Label) :
    R.corr i N (update V j (v+w)) f =
      R.corr i N (update V j v) f + R.corr i N (update V j w) f := by
  have h : R.field i N (v+w) (f j) = fun z =>
      R.field i N v (f j) z + R.field i N w (f j) z := funext (field_add R i N v w (f j))
  rw [corr_label,corr_label,corr_label,h]
  exact insert_add _ _ _ _ (factors_expansion R i N V f)
    (field_expansion R i N v _) (field_expansion R i N w _)

theorem corr_smul (c : ℂ) (v : Label) :
    R.corr i N (update V j (c • v)) f = c • R.corr i N (update V j v) f := by
  have h : R.field i N (c • v) (f j) = fun z =>
      c • R.field i N v (f j) z := funext (fun z => field_smul R i N v (f j) z c)
  rw [corr_label,corr_label,h]
  exact insert_scale _ _ _ _ _ _

theorem corr_sub (g : Test) :
    R.corr i N V f - R.corr i N V (update f j g) =
      R.corr i N V (update f j (f j-g)) := by
  have h : R.field i N (V j) (f j-g) = fun z =>
      R.field i N (V j) (f j) z - R.field i N (V j) g z := funext (field_sub R i N _ _ _)
  have e := corr_test R i N V f j (f j)
  rw [update_eq_self] at e
  rw [corr_test,corr_test,e,h]
  exact (insert_sub _ _ _ _ (factors_expansion R i N V f)
    (field_expansion R i N _ _) (field_expansion R i N _ _)).symm

#print axioms XuGap.CommonOS.factors
#print axioms XuGap.CommonOS.factors_expansion
#print axioms XuGap.CommonOS.corr_label
#print axioms XuGap.CommonOS.corr_test
#print axioms XuGap.CommonOS.corr_add
#print axioms XuGap.CommonOS.corr_smul
#print axioms XuGap.CommonOS.corr_sub

end XuGap.CommonOS
