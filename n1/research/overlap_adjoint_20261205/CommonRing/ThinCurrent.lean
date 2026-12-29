import CommonRing.ThinShell

/-! Derive the first shell primitive from the trace component of the same current.
The chosen derivative is the first undotted component. All component numbers are zero based. -/
noncomputable section
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1800000

variable {V : Type} [AddCommGroup V] [Module ℂ V] (A : CurlLine V)

def thinDerivative (Q : Fin 2 → Module.End ℂ V) (c : ℂ) (i j : Fin 2) : Module.End ℂ V :=
  c⁻¹ • (A.bar j * Q i + Q i * A.bar j)

structure ThinCurrent where
  Q : Fin 2 → Module.End ℂ V
  c : ℂ
  hc : c ≠ 0
  J : Fin 2 → Fin 2 → V
  φ : V
  cX : ℂ
  anomaly : cX ≠ 0
  chiral : ∀ i, A.bar i φ = 0
  trace : ∀ i, A.bar 1 (J i 0) - A.bar 0 (J i 1) = cX • Q i φ
  commute : ∀ x, Q 0 (thinDerivative A Q c 1 1 x) = thinDerivative A Q c 1 1 (Q 0 x)
  curl : A.R = thinDerivative A Q c 0 0 (J 1 0) - thinDerivative A Q c 1 0 (J 0 0)

variable {A} (F : ThinCurrent A)

theorem ThinCurrent.mixed (i j : Fin 2) (x : V) :
    A.bar j (F.Q i x) + F.Q i (A.bar j x) = F.c • thinDerivative A F.Q F.c i j x := by
  rw [thinDerivative,LinearMap.smul_apply,smul_smul,mul_inv_cancel₀ F.hc,one_smul]
  rfl

def ThinCurrent.descendant (i : Fin 2) := (-1 / (F.cX * F.c) : ℂ) • A.bar 0 (F.J i 0)

theorem ThinCurrent.descent (i : Fin 2) :
    A.bar 1 (F.descendant i) = thinDerivative A F.Q F.c i 0 F.φ := by
  have h := congrArg (A.bar 0) (F.trace i)
  rw [map_sub,A.square,sub_zero,map_smul,eq_neg_of_add_eq_zero_left (A.anti _)] at h
  have hq := F.mixed i 0 F.φ
  rw [F.chiral,map_zero,add_zero] at hq
  rw [hq,smul_smul] at h
  rw [ThinCurrent.descendant,map_smul,neg_div,one_div,neg_smul,← smul_neg,h,smul_smul,
    inv_mul_cancel₀ (mul_ne_zero F.anomaly F.hc),one_smul]

def ThinCurrent.density : ThinDensity A where
  Q := F.Q
  d i := thinDerivative A F.Q F.c i 1
  p := thinDerivative A F.Q F.c 0 0
  φ := F.φ
  a := F.descendant 0
  c := F.c
  nonzero := F.hc
  chiral := F.chiral 1
  descent := F.descent 0
  mixed i := F.mixed i 1
  commute := F.commute

#print axioms XuGap.NativeSchwartz.thinDerivative
#print axioms XuGap.NativeSchwartz.ThinCurrent
#print axioms XuGap.NativeSchwartz.ThinCurrent.mixed
#print axioms XuGap.NativeSchwartz.ThinCurrent.descendant
#print axioms XuGap.NativeSchwartz.ThinCurrent.descent
#print axioms XuGap.NativeSchwartz.ThinCurrent.density
end XuGap.NativeSchwartz
