import XuGap.CurrentScalar

/-!
# Descent in a determinant-one spin frame

Here z is the polarization retained by the current and t is its
complement. The one-form is linear in the retained polarization.
-/
noncomputable section
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : HookFrame V} {s : V} {c : ℂ} {z t : WeylPair}

def frameDet (z t : WeylPair) : ℂ := z 0 * t 1 - z 1 * t 0

theorem HookFrame.qq_det (R : HookFrame V) (hd : frameDet z t = 1) (A : V) :
    R.q t (R.q z A) = R.bar 1 (R.bar 0 A) := by
  have e (i : Fin 2) : R.bar i (R.bar i A) = 0 := by
    have h := R.square i i A
    rw [← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have k : R.bar 0 (R.bar 1 A) = -R.bar 1 (R.bar 0 A) :=
    eq_neg_of_add_eq_zero_left (R.square 0 1 A)
  calc
    _ = frameDet z t • R.bar 1 (R.bar 0 A) := by
      simp only [frameDet,HookFrame.q,spinEval,LinearMap.add_apply,
        LinearMap.smul_apply,map_add,map_smul,e,k]
      module
    _ = _ := by rw [hd,one_smul]

def currentCoefficient (c : ℂ) : ℂ := -1 / (2*c)

theorem coefficient_cancel (hc : c ≠ 0) : currentCoefficient c * c = -(1/2 : ℂ) := by
  unfold currentCoefficient
  field_simp
  ring

def HookFrame.firstRow (R : HookFrame V) (c : ℂ) (z : WeylPair)
    (i : Fin 2) (r : WeylPair) : V :=
  currentCoefficient c • R.q z (R.j i r)

variable (a : CurrentScalar R s c)
include a

theorem CurrentScalar.chiral (u : WeylPair) : R.q u s = 0 := by
  simp only [HookFrame.q,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    a.closed,smul_zero,add_zero]

theorem CurrentScalar.double (i j : Fin 2) :
    R.bar 1 (R.bar 0 (R.J i j)) = (-2*c) • R.d i j s := by
  have h := congrArg (R.bar j) (a.divergence i)
  have m := R.mixed i j s
  rw [a.closed,map_zero,add_zero] at m
  rw [map_sub,map_smul,m,smul_smul] at h
  have sq (k : Fin 2) (A : V) : R.bar k (R.bar k A) = 0 := by
    have u := R.square k k A
    rw [← two_smul ℂ] at u
    exact (smul_eq_zero.mp u).resolve_left two_ne_zero
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rw [sq,sub_zero] at h
    rw [eq_neg_of_add_eq_zero_left (R.square 1 0 (R.J i 0)),h,← neg_smul,neg_mul,mul_comm]
  rw [sq,zero_sub] at h
  rw [neg_eq_iff_eq_neg.mp h,← neg_smul,neg_mul,mul_comm]

theorem CurrentScalar.first (hd : frameDet z t = 1) (i : Fin 2) (r : WeylPair) :
    R.q t (R.firstRow c z i r) = R.p i r s := by
  have e : currentCoefficient c * (-2*c) = 1 := by
    rw [mul_left_comm,coefficient_cancel a.nonzero]
    norm_num
  rw [HookFrame.firstRow,map_smul,R.qq_det hd]
  simp only [HookFrame.j,HookFrame.p,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,a.double,smul_add]
  rw [smul_comm _ (r 0),smul_comm _ (r 1)]
  simp only [smul_smul (currentCoefficient c) (-2*c),e,one_smul]

theorem CurrentScalar.complement (hd : frameDet z t = 1) (i : Fin 2) :
    R.firstRow c z i t = (1/2:ℂ) • R.Q i s + currentCoefficient c • R.q t (R.j i z) := by
  have e : R.q t (R.j i z) - R.q z (R.j i t) = c • R.Q i s := by
    rw [← a.divergence i]
    calc
      _ = frameDet z t • (R.bar 1 (R.J i 0) - R.bar 0 (R.J i 1)) := by
        simp only [frameDet,HookFrame.q,HookFrame.j,spinEval,LinearMap.add_apply,
          LinearMap.smul_apply,map_add,map_smul]
        module
      _ = _ := by rw [hd,one_smul]
  rw [HookFrame.firstRow,show R.q z (R.j i t) = R.q t (R.j i z) - c • R.Q i s by rw [← e]; abel,
      smul_sub,smul_smul,coefficient_cancel a.nonzero]
  module

#print axioms XuGap.HookFrame.qq_det
#print axioms XuGap.coefficient_cancel
#print axioms XuGap.CurrentScalar.chiral
#print axioms XuGap.CurrentScalar.double
#print axioms XuGap.CurrentScalar.first
#print axioms XuGap.CurrentScalar.complement
end XuGap
