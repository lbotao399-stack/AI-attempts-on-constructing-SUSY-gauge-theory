import XuGap.EnergySlab
import XuGap.Resolution

/-!
# Differentiation in dilated time on both energy intervals
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem joint_axis (p : FourMomentum) (j : Fin 4) :
    ⟪jointVector p,axis j⟫_ℝ = component j p := by
  rw [real_inner_comm,jointVector_pair]
  rfl

theorem time_direction (b r : ℝ) :
    DirectionSymbol b (r • axis 0) (fun p => (r : ℂ) * (firstMoment b p : ℂ)) := by
  refine ⟨(firstMoment_bounded b).scale _,fun p hp => ?_⟩
  rw [real_inner_smul_right,joint_axis,component_zero,Complex.ofReal_mul]
  have h := (norm_nonneg _).trans hp
  by_cases hx : p.1 ≤ b <;> simp [firstMoment,energySymbol,hx,max_eq_left h]

theorem JointSpectrum.bandWave_add (b : ℝ) (x y : Momentum) :
    S.bandWave b (x+y) = S.bandWave b x * S.bandWave b y := by
  have hy : Commute (S.move y) (S.cut b) := S.U_cut _ _
  simp only [bandWave,S.move_add]
  rw [mul_assoc (S.move x),mul_assoc (S.move x),← mul_assoc (S.cut b),hy.symm.eq,
    mul_assoc (S.move y),S.nested le_rfl]

theorem JointSpectrum.time_at_zero (b r : ℝ) :
    HasDerivAt (fun t : ℝ => S.bandWave b (t • (r • axis 0)))
      ((Complex.I * (r:ℂ)) • S.HP b) 0 := by
  have h := S.bandWave_slope (time_direction b r)
  rw [S.scale _ (firstMoment_bounded _),smul_smul] at h
  exact h

theorem JointSpectrum.time_left (b r : ℝ) (x : Momentum) :
    HasLineDerivAt ℝ (fun y => S.bandWave b (r • y))
      ((Complex.I * (r:ℂ)) • (S.HP b * S.bandWave b (r • x))) x (axis 0) := by
  have h := (S.time_at_zero b r).mul_const (S.bandWave b (r • x))
  rw [smul_mul_assoc] at h
  unfold HasLineDerivAt
  simp_rw [smul_add,smul_comm r (_ : ℝ) (axis 0),add_comm (r • x),S.bandWave_add]
  exact h

theorem JointSpectrum.time_right (b r : ℝ) (x : Momentum) :
    HasLineDerivAt ℝ (fun y => S.bandWave b (-(r • y)))
      ((-(Complex.I * (r:ℂ))) • (S.bandWave b (-(r • x)) * S.HP b)) x (axis 0) := by
  have h := (S.time_at_zero b (-r)).const_mul (S.bandWave b (-(r • x)))
  rw [mul_smul_comm,Complex.ofReal_neg,mul_neg] at h
  unfold HasLineDerivAt
  simp_rw [smul_add,smul_comm r (_ : ℝ) (axis 0),neg_add,S.bandWave_add]
  simp_rw [neg_smul,smul_neg] at h
  rw [neg_smul]
  exact h

def JointSpectrum.slabLeft (a b r : ℝ) (x : Momentum) :=
  S.slab a b * S.bandWave b (r • x)

theorem JointSpectrum.slab_slope {a b : ℝ} (hab : a ≤ b) (r : ℝ) (x : Momentum) :
    HasLineDerivAt ℝ (S.slabLeft a b r) ((Complex.I * (r:ℂ)) •
      (S.read (slabMoment a b) * S.slabLeft a b r x)) x (axis 0) := by
  have h := S.time_left b r x
  unfold HasLineDerivAt at h ⊢
  have t := h.const_mul (S.slab a b)
  rw [mul_smul_comm,← mul_assoc (S.slab a b),← S.slab_generator hab,mul_assoc] at t
  exact t

#print axioms XuGap.joint_axis
#print axioms XuGap.time_direction
#print axioms XuGap.JointSpectrum.bandWave_add
#print axioms XuGap.JointSpectrum.time_at_zero
#print axioms XuGap.JointSpectrum.time_left
#print axioms XuGap.JointSpectrum.time_right
#print axioms XuGap.JointSpectrum.slab_slope

end XuGap
