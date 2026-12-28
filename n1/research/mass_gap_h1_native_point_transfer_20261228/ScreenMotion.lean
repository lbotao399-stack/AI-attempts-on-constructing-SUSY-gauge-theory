import D4Bridge.Screen
import D4Bridge.Transfer

/-!
# Two physical time derivatives from the same point block
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

variable {E : ℝ}

private theorem commutes {f : FourMomentum → ℂ} (hf : BoundedSymbol f)
    (E : ℝ) (j : ℕ) :
    S.read f * screen S E j = screen S E j * S.read f := by
  have aux (b : ℝ) : S.read f * S.cut b = S.cut b * S.read f := by
    rw [JointSpectrum.cut,← S.mul hf (energySymbol_bounded _),
      ← S.mul (energySymbol_bounded _) hf]
    congr 1
    funext p
    exact mul_comm _ _
  rw [screen,mul_sub,sub_mul,aux]
  split
  · rw [zero_mul,mul_zero]
  · rw [aux]

private theorem rev_moment (hE : 0 < E) (j : ℕ) :
    S.HP (E*((j+2 : ℕ) : ℝ)) * screen S E j =
      screen S E j * S.read (slabMoment (E*j) (E*((j+2 : ℕ) : ℝ))) := by
  rw [JointSpectrum.HP,commutes S (firstMoment_bounded _),← commutes S (slabMoment_bounded _ _)]
  exact (screen_moment S hE j).symm

def windowWave (E : ℝ) (j k : ℕ) (Y : H →L[ℂ] H) (x : Momentum) :=
  screen S E j * wave S (E*((j+2:ℕ):ℝ)) E⁻¹ x * Y *
    wave S (E*((k+2:ℕ):ℝ)) (-E⁻¹) x * screen S E k

theorem window_cont (hE : 0 < E) (j k : ℕ) (Y : H →L[ℂ] H) :
    Continuous (windowWave S E j k Y) := by
  have h (l : ℕ) (r : ℝ) : Continuous (wave S (E*l) r) :=
    (S.bandWave_cont (by positivity)).comp (continuous_const.smul continuous_id)
  exact (((continuous_const.mul (h _ _)).mul continuous_const).mul (h _ _)).mul continuous_const

theorem window_bound (E : ℝ) (j k : ℕ) (Y : H →L[ℂ] H) (x : Momentum) :
    ‖windowWave S E j k Y x‖ ≤ ‖Y‖ := by
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (screen_bound S E k)).trans ?_)
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (S.bandWave_norm _ _)).trans ?_)
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact (norm_mul_le _ _).trans (mul_le_one₀ (screen_bound _ _ _) (norm_nonneg _)
    (S.bandWave_norm _ _))

set_option synthInstance.maxHeartbeats 80000 in
theorem window_derivative (hE : 0 < E) (j k : ℕ) (Y : H →L[ℂ] H) (x : Momentum) :
    HasLineDerivAt ℝ (windowWave S E j k Y)
      (timeAction 1 (clock S E j) (clock S E k) (windowWave S E j k Y x))
      x ((1/2 : ℝ) • axis 0) := by
  let a := E*((j+2:ℕ):ℝ)
  let b := E*((k+2:ℕ):ℝ)
  have left := (S.time_left a E⁻¹ x).smul (1/2:ℝ)
  have right := (S.time_right b E⁻¹ x).smul (1/2:ℝ)
  unfold HasLineDerivAt at left right ⊢
  have der := (((left.const_mul (screen S E j)).mul_const Y).mul right).mul_const (screen S E k)
  let A := S.read (slabMoment (E*j) a)
  let B := S.read (slabMoment (E*k) b)
  let L := S.bandWave a (E⁻¹ • x)
  let R := S.bandWave b (-(E⁻¹ • x))
  let V := screen S E j * L * Y * R * screen S E k
  have hc : (↑(1/2 : ℝ) : ℂ) * (Complex.I * (↑(E⁻¹) : ℂ)) =
      Complex.I * (↑((2*E)⁻¹) : ℂ) := by push_cast; ring
  have hl : screen S E j * S.HP a = A * screen S E j := (screen_moment S hE j).symm
  have hr : S.HP b * screen S E k = screen S E k * B := rev_moment S hE k
  simp only [← Complex.coe_smul,smul_smul,hc,mul_neg,mul_smul_comm,smul_mul_assoc,
    add_mul,zero_mul,zero_smul,add_zero] at der
  simp only [← mul_assoc (screen S E j) (S.HP a),hl,mul_assoc] at der
  rw [hr] at der
  simp only [windowWave,wave,neg_smul E⁻¹]
  change HasDerivAt _ ((Complex.I * (↑(1:ℝ) : ℂ)) •
    (clock S E j * V - V * clock S E k)) _
  simp only [clock,V,L,R,Complex.ofReal_one,mul_one,mul_smul_comm,smul_mul_assoc,
    smul_sub,smul_smul,mul_assoc]
  simp only [sub_eq_add_neg,← neg_smul (Complex.I * (↑((2*E)⁻¹) : ℂ))]
  simp only [JointSpectrum.bandWave,mul_assoc] at der ⊢
  exact der

#print axioms XuGap.NativeSchwartz.windowWave
#print axioms XuGap.NativeSchwartz.window_cont
#print axioms XuGap.NativeSchwartz.window_bound
#print axioms XuGap.NativeSchwartz.window_derivative
end XuGap.NativeSchwartz
