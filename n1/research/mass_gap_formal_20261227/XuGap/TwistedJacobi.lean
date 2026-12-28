import XuGap.GradedNet

/-!
# Local commutators and parity, Xu D.2

Write Y = QA - AQ. Thus the symmetric operator used below is ΓY,
the negative of the symmetric operator in Xu's conventions. Both
signs of the resolvent parameter are used.
-/
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {Q A B G Y F : Module.End ℂ D}

def oddDiff (Q A : Module.End ℂ D) := Q * A - A * Q

def gradedDiff (Q F : Module.End ℂ D) (b : Bool) :=
  if b then Q * F + F * Q else oddDiff Q F

def twist (G Q A : Module.End ℂ D) := G * oddDiff Q A

theorem oddDiff_apply (Q A : Module.End ℂ D) (x : D) :
    oddDiff Q A x = Q (A x) - A (Q x) := rfl

theorem Grading.involutive [CompleteSpace H] (g : Grading D) : g.core * g.core = 1 :=
  LinearMap.ext fun x => Subtype.ext (g.involution x)

theorem Grading.symmetric [CompleteSpace H] (g : Grading D) : g.core.IsSymmetric := by
  intro x y
  change ⟪g.sign x,(y : H)⟫_ℂ = ⟪(x : H),g.sign y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right,g.hermitian]

theorem Grading.core_norm [CompleteSpace H] (g : Grading D) (x : D) : ‖g.core x‖ = ‖x‖ := by
  have h : g.core (g.core x) = x := Subtype.ext (g.involution x)
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (g.core x),g.symmetric,h,
    ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

theorem oddDiff_skew (hq : Q.IsSymmetric) (ha : A.IsSymmetric) (x y : D) :
    ⟪oddDiff Q A x,y⟫_ℂ = ⟪x,-oddDiff Q A y⟫_ℂ := by
  rw [oddDiff_apply,oddDiff_apply,inner_sub_left,hq,ha,ha,hq,
    neg_sub,inner_sub_right]

theorem oddDiff_odd (hq : Q * G = -(G * Q)) (ha : Commute A G) :
    oddDiff Q A * G = -(G * oddDiff Q A) := by
  unfold oddDiff
  rw [sub_mul,mul_assoc,ha.eq,← mul_assoc,hq,mul_assoc A,hq]
  apply LinearMap.ext
  intro x
  have hac : ∀ v, A (G v) = G (A v) := fun v => LinearMap.congr_fun ha.eq v
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.neg_apply,map_neg,map_sub,hac]
  abel

theorem twist_symmetric (hs : G.IsSymmetric) (hq : Q.IsSymmetric) (ha : A.IsSymmetric)
    (ho : Q * G = -(G * Q)) (he : Commute A G) : (twist G Q A).IsSymmetric := by
  intro x y
  have h := oddDiff_odd ho he
  rw [twist,Module.End.mul_apply,hs,oddDiff_skew hq ha,← Module.End.mul_apply,h,
    LinearMap.neg_apply,neg_neg]

theorem graded_twist_commutes (b : Bool) (hg : F * G = if b then -(G * F) else G * F)
    (ha : Commute A F) (hv : Commute A (gradedDiff Q F b)) : Commute (twist G Q A) F := by
  change G * oddDiff Q A * F = F * (G * oddDiff Q A)
  rw [mul_assoc,← mul_assoc F,hg]
  cases b
  · have e : oddDiff Q A * F = F * oddDiff Q A := by
      have he : A * (Q * F - F * Q) = (Q * F - F * Q) * A := hv.eq
      rw [mul_sub,← mul_assoc A F,ha.eq,sub_mul] at he
      unfold oddDiff
      rw [sub_mul,mul_assoc,ha.eq,mul_assoc A,eq_add_of_sub_eq he]
      simp only [mul_sub,mul_assoc]
      abel
    simp only [Bool.false_eq_true,if_false,e,mul_assoc]
  · have e : oddDiff Q A * F = -(F * oddDiff Q A) := by
      have he : A * (Q * F + F * Q) = (Q * F + F * Q) * A := hv.eq
      rw [mul_add,← mul_assoc A F,ha.eq,add_mul] at he
      unfold oddDiff
      rw [sub_mul,mul_assoc,ha.eq,mul_assoc A,eq_sub_of_add_eq he]
      simp only [mul_sub,mul_assoc]
      abel
    rw [if_pos rfl,e]
    apply LinearMap.ext
    intro x
    simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg]

theorem twist_remove (hs : G * G = 1) (he : Commute B G) (hc : Commute (twist G Q A) B) :
    Commute (oddDiff Q A) B := by
  have h : G * (G * oddDiff Q A * B) = G * (B * (G * oddDiff Q A)) :=
    congrArg (G * ·) hc.eq
  rw [← mul_assoc,← mul_assoc,hs,one_mul,← mul_assoc B,he.eq,
    ← mul_assoc G (G * B),← mul_assoc,hs,one_mul] at h
  exact h

theorem oddDiff_square (Q A : Module.End ℂ D) :
    oddDiff Q A * Q + Q * oddDiff Q A = oddDiff (Q*Q) A := by
  unfold oddDiff
  simp only [sub_mul,mul_sub,mul_assoc]
  abel

theorem locality_jacobi (hc : Commute (oddDiff Q A) B)
    (hd : Commute (oddDiff (Q * Q) A) B) :
    oddDiff Q A * oddDiff Q B + oddDiff Q B * oddDiff Q A = 0 := by
  have h := hd.eq
  rw [← oddDiff_square] at h
  let Y := oddDiff Q A
  have he : Y * B = B * Y := hc.eq
  change Y * (Q * B - B * Q) + (Q * B - B * Q) * Y = 0
  rw [mul_sub,sub_mul,← mul_assoc Y B,mul_assoc Q B,
    congrArg (· * Q) he,congrArg (Q * ·) he.symm]
  calc
    _ = (Y * Q + Q * Y) * B - B * (Y * Q + Q * Y) := by
      simp only [add_mul,mul_add,mul_assoc]
      abel
    _ = 0 := sub_eq_zero.mpr h

theorem CoreField.parity_map [CompleteSpace H] {g : Grading D} {F : CoreField D} {b : Bool}
    (h : F.Homogeneous g b) :
    F.act * g.core = if b then -(g.core * F.act) else g.core * F.act := by
  apply LinearMap.ext
  intro x
  cases b
  · exact Subtype.ext (h x)
  · exact Subtype.ext (h x)

#print axioms XuGap.oddDiff_apply
#print axioms XuGap.Grading.involutive
#print axioms XuGap.Grading.symmetric
#print axioms XuGap.Grading.core_norm
#print axioms XuGap.oddDiff_skew
#print axioms XuGap.oddDiff_odd
#print axioms XuGap.twist_symmetric
#print axioms XuGap.graded_twist_commutes
#print axioms XuGap.twist_remove
#print axioms XuGap.oddDiff_square
#print axioms XuGap.locality_jacobi
#print axioms XuGap.CoreField.parity_map

end XuGap
