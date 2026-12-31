import ChargeLimit.CenterWords
import ChargeLimit.ContactAnomaly

/-! The two odd charge projectors act in centered variables. The
sign choice labels the eigenvalue of the actual axial quarter turn. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Contact (turn)
open Complex

def phase (u : Bool) : ℂ := if u then I else -I

lemma phase_sq (u : Bool) : phase u * phase u = -1 := by
  cases u <;> simp [phase]

lemma phase_flip (u : Bool) : phase (!u) = -phase u := by
  cases u <;> simp [phase]

def part (u : Bool) (X : Grassmann N) : Grassmann N :=
  (1/2:ℂ) • (X - phase u • turn N X)

def odd (X : Grassmann N) := Finite.flip N X = -X

lemma combine (u : Bool) (X : Grassmann N) : part u X + part (!u) X = X := by
  rw [part,part,phase_flip,neg_smul]
  module

lemma eigen (u : Bool) (h : odd X) : turn N (part u X) = phase u • part u X := by
  change Finite.flip N X = -X at h
  rw [part,map_smul,map_sub,map_smul,Contact.turn_twice,h,smul_neg,sub_neg_eq_add,
    smul_comm (phase u) (1/2:ℂ),smul_sub,smul_smul,phase_sq,neg_one_smul,
    sub_neg_eq_add,add_comm]

lemma reject (z : ℂ) (u : Bool) (h : z * phase u = 1) : z * phase (!u) ≠ 1 := by
  rw [phase_flip,mul_neg,h]
  norm_num

theorem definite {k : ℕ} {Z : Finite.MatrixZ} {l : Fin k → Paper.Field}
    (he : ∀ i, Finite.EigenRow Z (l i)) {y : Fin k → Lattice N} (hy : Function.Injective y)
    (U : GaugeField (N*2)) :
    turn N (ext Z l y U) = (∏ j, Finite.phase (l j)) • ext Z l y U := by
  rw [ext_raw _ _ hy]
  exact ((Finite.quarter_acts U).word Z (Finite.sites l y)).trans (Finite.eigen_word he y U)

end ChargeLimit.Center
