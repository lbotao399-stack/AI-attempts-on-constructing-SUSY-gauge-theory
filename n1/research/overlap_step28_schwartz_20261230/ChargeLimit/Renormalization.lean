import ChargeLimit.IndependentLabels
import ChargeLimit.PlaquetteReverse

/-! An exact compression on the microscopic input columns, plus
the alternating extension on the output rows. All matrices may
be singular and complex. No bound is assumed on their entries. -/
noncomputable section
open Paper
namespace ChargeLimit.Coordinates
open Finite
variable {N : ℕ+} (W : ArrayZ) (Z : Matrix Paper.Field Paper.Field ℂ)

theorem microscopic (x : Lattice N) (U : GaugeField (N*2)) (l : Paper.Field) :
    latticeField x U l = orient l • latticeField x U (pick l).val := by
  cases l with
  | bilinear => exact (one_smul _ _).symm
  | strength i j α =>
    rcases lt_trichotomy i j with h|h|h
    · simp [pick,orient,h]
    · subst j
      simp [pick,orient,lattice_diagonal]
    · simp [pick,orient,h,not_lt_of_ge h.le,lattice_reverse U x i j]

def Grading (W : ArrayZ) : Prop :=
  ∀ a b, ¬ (a.val.fermionic ↔ b.val.fermionic) → W a b = 0

def expand (W : ArrayZ) : Matrix Paper.Field Paper.Field ℂ :=
  Matrix.of fun l m => ∑ b : Label, if b.val = m then orient l * W (pick l) b else 0

def contract (Z : Matrix Paper.Field Paper.Field ℂ) : ArrayZ :=
  Matrix.of fun a b => ∑ m : Paper.Field,
    if pick m = b then Z a.val m * orient m else 0

lemma expand_label (l : Paper.Field) (b : Label) :
    expand W l b.val = orient l * W (pick l) b := by
  simp [expand,Subtype.val_inj]

lemma expand_zero (l m : Paper.Field) (hm : keep m = false) : expand W l m = 0 := by
  simp only [expand,Matrix.of_apply]
  refine Finset.sum_eq_zero fun b _ => if_neg fun he => ?_
  rw [← he,b.property] at hm
  contradiction

lemma expand_independent (a b : Label) : expand W a.val b.val = W a b := by
  rw [expand_label,orient_label,pick_label,one_mul]

lemma contract_expand : contract (expand W) = W := by
  ext a b
  simp only [contract,Matrix.of_apply]
  refine (Finset.sum_eq_single b.val ?_ (by simp)).trans ?_
  · intro m _ hm
    cases hk : keep m with
    | false => simp [expand_zero W _ m hk]
    | true =>
      have hp : pick m = (⟨m,hk⟩ : Label) := pick_label ⟨m,hk⟩
      exact if_neg fun he => hm (congrArg Subtype.val (hp.symm.trans he))
  simp [expand_independent]

lemma expand_graded {W : ArrayZ} (h : Grading W) : Finite.Graded (expand W) := by
  intro l m hm
  simp only [expand,Matrix.of_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  split
  · rename_i e
    subst m
    rw [h _ _ (fun g => hm ((pick_parity l).symm.trans g)),mul_zero]
  rfl

lemma contract_graded {Z : Matrix Paper.Field Paper.Field ℂ} (h : Finite.Graded Z) :
    Grading (contract Z) := by
  intro a b hab
  simp only [contract,Matrix.of_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  split
  · rename_i e
    subst b
    rw [h _ _ (fun g => hab (g.trans (pick_parity m).symm)),zero_mul]
  rfl

lemma independent_sum (x : Lattice N) (U : GaugeField (N*2)) (l : Paper.Field) :
    Finite.mixed (expand W) x U l =
      orient l • ∑ b : Label, W (pick l) b • latticeField x U b.val := by
  simp only [Finite.mixed,expand,Matrix.of_apply,Finset.sum_smul]
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [ite_smul,mul_smul]

lemma contracted_sum (x : Lattice N) (U : GaugeField (N*2)) (a : Label) :
    ∑ b : Label, contract Z a b • latticeField x U b.val = Finite.mixed Z x U a.val := by
  simp only [contract,Matrix.of_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [ite_smul,mul_smul]
  rw [← microscopic x U m]

theorem mixed_contract (x : Lattice N) (U : GaugeField (N*2)) (l : Paper.Field) :
    Finite.mixed (expand (contract Z)) x U l = orient l • Finite.mixed Z x U (pick l).val := by
  rw [independent_sum,contracted_sum]

end ChargeLimit.Coordinates
