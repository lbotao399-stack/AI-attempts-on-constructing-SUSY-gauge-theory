import ChargeLimit.CubeProject

/-! Conversion of the two ordered products in the article to the earlier current basis. The half in the original Clifford contraction is retained. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

def classical (c : Bool) : Kernel := (1/2:ℂ) • S c
def force (c : Bool) : Kernel := (1/4:ℂ) • (T c - S c)

lemma classical_current (c : Bool) : Current c (classical c) :=
  (space c).smul_mem _ (S_current c)

lemma force_current (c : Bool) : Current c (force c) :=
  (space c).smul_mem _ ((space c).sub_mem (T_current c) (S_current c))

lemma force_combo (c : Bool) : force c = combo c (-1/4) (1/4) := by
  rw [force,combo,smul_sub,neg_div,neg_smul]
  abel

lemma force_ne (c : Bool) : force c ≠ 0 := by
  rw [force_combo,Ne,independent]
  norm_num

def combine (c : Bool) (u v : ℂ) : Kernel := u • classical c + v • force c

theorem convert (c : Bool) (u v : ℂ) :
    combine c u v = combo c (u/2-v/4) (v/4) := by
  rw [combine,classical,force,smul_smul,smul_smul,smul_sub,combo,sub_smul]
  rw [show u*(1/2) = u/2 by ring,show v*(1/4) = v/4 by ring]
  abel

theorem inverse (c : Bool) (z y : ℂ) :
    combo c z y = combine c (2*(z+y)) (4*y) := by
  rw [convert]
  congr 1 <;> ring

lemma combine_current (c : Bool) (u v : ℂ) : Current c (combine c u v) := by
  rw [convert]
  exact combo_current _ _ _

lemma combine_neutral (c : Bool) (u v : ℂ) :
    combine c u v = 0 ↔ u = 0 ∧ v = 0 := by
  rw [convert,independent]
  constructor
  · rintro ⟨he,hv⟩
    have h : v = 0 := (div_eq_zero_iff.mp hv).resolve_right (by norm_num)
    rw [h,zero_div,sub_zero] at he
    exact ⟨(div_eq_zero_iff.mp he).resolve_right (by norm_num),h⟩
  rintro ⟨rfl,rfl⟩
  simp

end ChargeLimit.Channel
