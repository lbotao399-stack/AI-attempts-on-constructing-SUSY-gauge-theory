import ChargeLimit.CenterCubic
import ChargeLimit.CenterSupport

/-! A single force with the true overall minus sign and with the
odd root on its right. Even its score multiplies no separated contact. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

def hit (g : ℂ) (D : FieldOp N) (p : Component N) :=
  -(g • gluino p + cubic D p)

def extra (D : FieldOp N) (p : Component N) (X : Grassmann N) :=
  append p (external D X)

theorem hit_full (g : ℂ) (h : (C N * D)ᵀ = -(C N * D))
    (p : Component N) (A : Grassmann N) :
    convertRaw N (A * (-(g • 1 + form (C N * D)) * gluino p)) =
      convertRaw N A * hit g D p + extra D p (convertRaw N A) -
      (g • delta p (convertRaw N A) + delta p (convertRaw N A) * quadratic D) := by
  rw [neg_mul,add_mul,smul_mul_assoc,one_mul,mul_neg,mul_add,mul_smul_comm,
    map_neg,map_add,map_smul,insert,append_eq,full h,smul_add,hit,extra,
    mul_neg,mul_add,mul_smul_comm]
  abel

theorem hit_away (g : ℂ) (h : (C N * D)ᵀ = -(C N * D))
    (p : Component N) (A : Grassmann N) (ha : delta p (convertRaw N A) = 0) :
    convertRaw N (A * (-(g • 1 + form (C N * D)) * gluino p)) =
      convertRaw N A * hit g D p + extra D p (convertRaw N A) := by
  rw [hit_full g h,ha,zero_mul,smul_zero,add_zero,sub_zero]

end ChargeLimit.Center
