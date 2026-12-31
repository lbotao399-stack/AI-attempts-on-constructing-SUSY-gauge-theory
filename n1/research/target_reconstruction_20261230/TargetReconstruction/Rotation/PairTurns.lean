import TargetReconstruction.Rotation.Rate
import TargetReconstruction.Rotation.IntegrateGenerate

/-! # Lifts and common positive-time rays for quarter turns -/

namespace TargetReconstruction.Rotation.Pair
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

open Integration

private def Lift (R : Matrix (Fin 4) (Fin 4) ℝ) :=
  ∃ A B : SL2, A.val ∈ unitaryGroup _ ℂ ∧ B.val ∈ unitaryGroup _ ℂ ∧ Turns A B R

private lemma Lift.mul {R U} (h : Lift R) (g : Lift U) : Lift (R * U) := by
  obtain ⟨A,B,a,b,f⟩ := h
  obtain ⟨C,D,c,d,k⟩ := g
  refine ⟨A*C,B*D,(unitaryGroup _ ℂ).mul_mem a c,(unitaryGroup _ ℂ).mul_mem b d,?_⟩
  intro x
  rw [← mulVec_mulVec]
  exact compose (R := moved R) (U := moved U) f k x

private lemma plane {a b : Fin 4} (hab : a ≠ b) {u v : ℝ → SL2} (hu : Circle u) (hv : Circle v)
    (h : ∀ t, Turns (u t) (v t) (planar a b (2*t))) : Lift (quarterTurn a b) := by
  refine ⟨_,_,hu.unitary (Real.pi/4),hv.unitary (Real.pi/4),?_⟩
  have e : planar a b (2*(Real.pi/4)) = quarterTurn a b := by
    ext i j
    rw [show 2*(Real.pi/4) = Real.pi/2 by ring]
    simp only [planar, Real.cos_pi_div_two, Real.sin_pi_div_two, quarterTurn]
    split_ifs <;> simp_all
  rw [← e]
  exact h _

private lemma reverse {a b : Fin 4} (hab : a ≠ b) (h : Lift (quarterTurn a b)) :
    Lift (quarterTurn b a) := by
  have e : quarterTurn a b * quarterTurn a b * quarterTurn a b = quarterTurn b a := by
    have col (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
        (M * quarterTurn a b) i j = if j = a then M i b else if j = b then -M i a else M i j := by
      by_cases ja : j = a
      · simp [ja, Matrix.mul_apply, quarterTurn]
      by_cases jb : j = b
      · simp [jb, Matrix.mul_apply, quarterTurn, hab.symm]
      simp [Matrix.mul_apply, quarterTurn, ja, jb]
    ext i j
    simp only [col, quarterTurn]
    split_ifs <;> simp_all
  rw [← e]
  exact (h.mul h).mul h

set_option maxHeartbeats 1000000 in
private lemma allPlanes {a b : Fin 4} (hab : a ≠ b) : Lift (quarterTurn a b) := by
  have p23 := plane (a := 2) (b := 3) (by decide) zCircle zCircle liftZ
  have p01 := plane (a := 0) (b := 1) (by decide) zCircle.neg zCircle liftZNeg
  have p02 := plane (a := 0) (b := 2) (by decide) yCircle yCircle liftY
  have p13 := plane (a := 1) (b := 3) (by decide) yCircle yCircle.neg liftYNeg
  have p03 : Lift (quarterTurn 0 3) := by
    rw [show quarterTurn 0 3 = quarterTurn 2 3 * quarterTurn 0 2 * quarterTurn 3 2 by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, quarterTurn] <;> norm_num]
    exact (p23.mul p02).mul (reverse (by decide) p23)
  have p12 : Lift (quarterTurn 1 2) := by
    rw [show quarterTurn 1 2 = quarterTurn 0 1 * quarterTurn 0 2 * quarterTurn 1 0 by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, quarterTurn] <;> norm_num]
    exact (p01.mul p02).mul (reverse (by decide) p01)
  fin_cases a <;> fin_cases b <;> first | contradiction | assumption | exact reverse (by decide) (by assumption)

lemma lift {a b : Fin 4} (hab : a ≠ b) : ∃ A B, RightAngle A B ∧ Turns A B (quarterTurn a b) := by
  obtain ⟨A,B,u,v,h⟩ := allPlanes hab
  refine ⟨A,B,⟨u,v,_,h,?_⟩,h⟩
  intro i j
  unfold quarterTurn
  split_ifs <;> simp

lemma ray {a b : Fin 4} (hab : a ≠ b) :
    ∃ p : ℝ → Space, (∀ t, p t 3 = t) ∧ (∀ t, moved (quarterTurn a b) (p t) 3 = t) := by
  let p (t : ℝ) : Space := WithLp.toLp 2 fun i => if i = 3 then t else if i = b then -t else t
  refine ⟨p,fun t => by simp [p],fun t => ?_⟩
  have row (i : Fin 4) : quarterTurn a b 3 i =
      if i = a then (if b = 3 then 1 else 0) else if i = b then (if a = 3 then -1 else 0)
      else if i = 3 then 1 else 0 := by simp [quarterTurn, eq_comm (a := (3 : Fin 4))]
  by_cases ha : a = 3
  · have r (i : Fin 4) : quarterTurn a b 3 i = if i = b then -1 else 0 := by
      rw [row]; split_ifs <;> simp_all
    simp [moved,mulVec,dotProduct,r] <;> simp [p,show b ≠ 3 by grind]
  by_cases hb : b = 3
  · have r (i : Fin 4) : quarterTurn a b 3 i = if i = a then 1 else 0 := by
      rw [row]; split_ifs <;> simp_all
    simp [moved,mulVec,dotProduct,r] <;> simp [p,ha,hab]
  have r (i : Fin 4) : quarterTurn a b 3 i = if i = 3 then 1 else 0 := by
    rw [row]; split_ifs <;> simp_all
  simp [moved,mulVec,dotProduct,r] <;> simp [p]

end
end TargetReconstruction.Rotation.Pair
