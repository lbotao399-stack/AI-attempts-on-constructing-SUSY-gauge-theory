import ChargeLimit.LabelRelation
import ChargeLimit.IndependentLabels

/-! The same reduction on the continuum side. The identity of
boundary products is upgraded to equality of ordered joint tests
by uniqueness of the momentum distribution. -/
noncomputable section
open Paper
open scoped SchwartzMap InnerProductSpace
namespace ChargeLimit.Coordinates
open Physical Ordered Tubes Reconstruction
variable {k : ℕ} {T : QuantumTheory}

lemma field (W : IsWightman T) (l : Paper.Field) (f : Test) (v : T.domain) :
    T.field l f v = orient l • T.field (pick l).val f v := by
  cases l with
  | bilinear => exact (one_smul _ _).symm
  | strength i j α =>
    rcases lt_trichotomy i j with h|h|h
    · simp [pick,orient,h]
    · subst j
      have hz : (2:ℂ) • T.field (.strength i i α) f v = 0 := by
        rw [two_smul,← eq_neg_iff_add_eq_zero]
        exact W.antisymmetric _ _ _ _ _
      simp [pick,orient,(smul_eq_zero.mp hz).resolve_left (by norm_num)]
    · simp [pick,orient,h,not_lt_of_ge h.le,W.antisymmetric i j α f v]

lemma action (W : IsWightman T) (l : Fin k → Paper.Field) (f : Fin k → Test)
    (v : T.domain) : product T (tuple l f) v = coeff l • product T (tuple (primary l) f) v := by
  induction k with
  | zero => simp [tuple,coeff]
  | succ k ih =>
    have ht := ih (fun j => l j.succ) (fun j => f j.succ)
    simp only [tuple,coeff,primary] at ht ⊢
    rw [List.ofFn_succ,List.ofFn_succ,Fin.prod_univ_succ]
    simp only [product,Module.End.mul_apply]
    rw [ht,field W (l 0),map_smul,mul_smul]

lemma sector_reduction (W : IsWightman T) (l : Fin k → Paper.Field) (f : Fin k → Test) :
    (sector T).moment (tuple l f) = coeff l * (sector T).moment (tuple (primary l) f) := by
  rw [sector_moment W,sector_moment W]
  unfold vacuumNumber vec
  rw [action W l,Submodule.coe_smul,inner_smul_right]

theorem schwinger_reduction (W : IsWightman T) (l : Fin k → Paper.Field)
    (f : 𝓢(Points k,ℂ)) (hf : TimeOrdered f) :
    T.schwinger l f = coeff l * T.schwinger (primary l) f := by
  have hw : WightmanData (sector T) := numbers_of_sector W (fun _ _ _ _ => rfl)
  have he : Envelope (sector T) := envelope_of_spectral hw.regular
    ⟨hw.numbers.fields hw.regular,hw.numbers.invariant,hw.energy⟩
  exact (moment_relation he he (coeff_factor l)).mpr (sector_reduction W l) f hf

end ChargeLimit.Coordinates
