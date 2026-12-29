import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer depth and the positive regulator on a fixed plateau

Both upward roundings appear in the bounds. The mesh is A L^(-N)
where A includes the fixed starting level.
-/

noncomputable section
open Filter Topology
namespace XuGap.Measured.Window

def depth (θ : ℝ) (n : ℕ) : ℝ := (⌈(n : ℝ)^θ⌉₊ : ℝ)
def rootDepth (θ : ℝ) (n : ℕ) : ℝ := (⌈√(depth θ n)⌉₊ : ℝ)
def sea (θ L : ℝ) (n : ℕ) := L^(-rootDepth θ n)
def mesh (A L : ℝ) (n : ℕ) := A * L^(-(n : ℝ))

theorem depth_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ depth θ n := Nat.cast_nonneg _

theorem root_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ rootDepth θ n := Nat.cast_nonneg _

theorem root_bounds (θ : ℝ) (n : ℕ) :
    (n : ℝ)^(θ/2) ≤ √(depth θ n) ∧ √(depth θ n) ≤ rootDepth θ n ∧
    rootDepth θ n < √(depth θ n) + 1 := by
  refine ⟨?_, Nat.le_ceil _, Nat.ceil_lt_add_one (Real.sqrt_nonneg _)⟩
  have h := Real.sqrt_le_sqrt (Nat.le_ceil ((n : ℝ)^θ))
  rw [Real.sqrt_eq_rpow ((n : ℝ)^θ), ← Real.rpow_mul (Nat.cast_nonneg _),
    show θ * (1/(2 : ℝ)) = θ/2 by ring] at h
  exact h

theorem depth_le {θ : ℝ} (hθ : θ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    depth θ n ≤ (n : ℝ) := by
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have k : (n : ℝ)^θ ≤ (n : ℝ) := (Real.rpow_le_rpow_of_exponent_le h hθ).trans_eq
    (Real.rpow_one _)
  exact Nat.cast_le.mpr (Nat.ceil_le.mpr k)

theorem sqrt_infty {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ => √(depth θ n)) atTop atTop := by
  have p : Tendsto (fun n : ℕ => (n : ℝ)^(θ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < θ/2)).comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono (fun n => (root_bounds θ n).1) p

theorem root_infty {θ : ℝ} (hθ : 0 < θ) : Tendsto (rootDepth θ) atTop atTop :=
  tendsto_atTop_mono (fun n => (root_bounds θ n).2.1) (sqrt_infty hθ)

theorem power_exp {L : ℝ} (hL : 0 < L) (x : ℝ) :
    L^(-x) = Real.exp (-(Real.log L * x)) := by
  rw [Real.rpow_def_of_pos hL, mul_neg]

theorem sea_limit {θ L : ℝ} (hθ : 0 < θ) (hL : 1 < L) :
    Tendsto (sea θ L) atTop (𝓝 0) := by
  have h : Tendsto (fun n => - (Real.log L * rootDepth θ n)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((root_infty hθ).const_mul_atTop (Real.log_pos hL))
  refine (Real.tendsto_exp_atBot.comp h).congr' ?_
  filter_upwards with n
  exact (power_exp (zero_lt_one.trans hL) _).symm

theorem mesh_limit {L : ℝ} (A : ℝ) (hL : 1 < L) :
    Tendsto (mesh A L) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => - (Real.log L * (n : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (Real.log_pos hL))
  have t := (Real.tendsto_exp_atBot.comp h).const_mul A
  rw [mul_zero] at t
  refine t.congr' ?_
  filter_upwards with n
  exact congrArg (A * ·) (power_exp (zero_lt_one.trans hL) _).symm

theorem common_mass {θ L A : ℝ} (hθ : 0 < θ) (hL : 1 < L) (hA : 0 < A) :
    (∀ n, 0 < mesh A L n * sea θ L n) ∧
    Tendsto (fun n => mesh A L n * sea θ L n) atTop (𝓝 0) ∧
    Tendsto (fun n => mesh A L n * sea θ L n / mesh A L n) atTop (𝓝 0) := by
  have h : 0 < L := zero_lt_one.trans hL
  have m : ∀ n, 0 < mesh A L n := fun n => mul_pos hA (Real.rpow_pos_of_pos h _)
  refine ⟨fun n => mul_pos (m n) (Real.rpow_pos_of_pos h _), ?_, ?_⟩
  · simpa only [mul_zero] using (mesh_limit A hL).mul (sea_limit hθ hL)
  · refine (sea_limit hθ hL).congr' ?_
    filter_upwards with n
    exact (mul_div_cancel_left₀ _ (m n).ne').symm

#print axioms XuGap.Measured.Window.depth
#print axioms XuGap.Measured.Window.rootDepth
#print axioms XuGap.Measured.Window.sea
#print axioms XuGap.Measured.Window.mesh
#print axioms XuGap.Measured.Window.depth_nonneg
#print axioms XuGap.Measured.Window.root_nonneg
#print axioms XuGap.Measured.Window.root_bounds
#print axioms XuGap.Measured.Window.depth_le
#print axioms XuGap.Measured.Window.sqrt_infty
#print axioms XuGap.Measured.Window.root_infty
#print axioms XuGap.Measured.Window.power_exp
#print axioms XuGap.Measured.Window.sea_limit
#print axioms XuGap.Measured.Window.mesh_limit
#print axioms XuGap.Measured.Window.common_mass

end XuGap.Measured.Window
