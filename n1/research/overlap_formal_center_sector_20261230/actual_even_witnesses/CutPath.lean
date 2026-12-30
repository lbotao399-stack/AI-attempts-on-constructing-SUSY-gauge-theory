import EvenAnchor

/-! A real deformation through the double-wrap Pauli representative.
On a cut use A for R and B for L, and distinct a,b in R. Both wrap
lifts in links differ from the negative Pauli convention by the center.
No fermion boundary sign is inserted into a gauge link. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

/-- Fundamental rotation about the y-axis, with argument equal to the half-angle. -/
def turnMat (s : ℝ) : Op F :=
  !![(Real.cos s : ℂ), -(Real.sin s : ℂ); (Real.sin s : ℂ), (Real.cos s : ℂ)]

theorem turn_sq (s : ℝ) : (Real.cos s : ℂ)^2 + (Real.sin s : ℂ)^2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq s

theorem turn_unitary (s : ℝ) : turnMat s ∈ unitary (Op F) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply] <;>
    simp [turnMat, F, Fin.sum_univ_succ, Matrix.star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    first | ring1 | linear_combination turn_sq s

theorem turn_det (s : ℝ) : (turnMat s).det = 1 := by
  simp [Matrix.det_fin_two, turnMat, -Complex.ofReal_cos, -Complex.ofReal_sin]
  linear_combination turn_sq s

def turn (s : ℝ) : E := ⟨⟨turnMat s, turn_unitary s⟩, turn_det s⟩

theorem turn_fund (s : ℝ) : fund (turn s) = turnMat s := rfl

theorem turn_zero : turn 0 = 1 := by
  apply group.mat_injective
  change turnMat 0 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnMat]

theorem turn_cont : Continuous turn := by
  have hm : Continuous turnMat := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp only [turnMat] <;> fun_prop
  exact (hm.subtype_mk turn_unitary).subtype_mk turn_det

def cutPhase {N : Side} (B : Axis → Bool) (x : Site N) : ℝ :=
  (Real.pi / N.val) * ∑ i : Axis, if B i then ((x i).val : ℝ) else 0

def cutProfile {N : Side} (B : Axis → Bool) (a b : Axis) (x : Site N) (i : Axis) : ℝ :=
  if i = a then Real.cos (cutPhase B x)
  else if i = b then Real.sin (cutPhase B x) else 0

def cutPath {N : Side} (A B : Axis → Bool) (a b : Axis) (t : ℝ) : Bkg N :=
  fun e => turn (t * cutProfile B a b e.1 e.2 / 2) * links A B e

theorem cutPath_zero (N : Side) (A B : Axis → Bool) (a b : Axis) :
    cutPath (N:=N) A B a b 0 = links A B := by
  funext e
  simp [cutPath, turn_zero]

theorem cutPath_cont (N : Side) (A B : Axis → Bool) (a b : Axis) :
    Continuous (cutPath (N:=N) A B a b) := by
  refine continuous_pi fun e => ?_
  exact (turn_cont.comp ((continuous_id.mul continuous_const).div_const 2)).mul continuous_const

theorem cutPath_positive (β : ℝ) (N : Side) (A B : Axis → Bool) (a b : Axis) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < gaugeDensity β (faces A B) (cutPath (N:=N) A B a b t) := by
  have hc := (gaugeDensity_cont β (faces A B)).comp (cutPath_cont N A B a b)
  exact continuousAt_const.eventually_lt hc.continuousAt (by
    rw [cutPath_zero]
    exact links_positive β N A B)

theorem cutPath_support (β : ℝ) (N : Side) (A B : Axis → Bool) (a b : Axis) :
    ∀ᶠ t in 𝓝 (0 : ℝ), cutPath (N:=N) A B a b t ∈ tsupport (gaugeDensity β (faces A B)) :=
  (cutPath_positive β N A B a b).mono fun _ h =>
    subset_closure (Function.mem_support.mpr h.ne')

theorem cutPath_cap (N : Side) (A B : Axis → Bool) (a b : Axis) :
    ∀ᶠ t in 𝓝 (0 : ℝ), PlaqBound matter (cutPath (N:=N) A B a b t) (1/60) :=
  (cutPath_support 0 N A B a b).mono fun _ h => support_cap 0 _ (faces_sym N A B) _ h

theorem turn_pauli (s : ℝ) :
    fund (turn s) = (Real.cos s : ℂ) • (1 : Op F) -
      (Real.sin s : ℂ) • (Complex.I • pauli 1) := by
  rw [turn_fund]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turnMat, pauli, Complex.I_mul_I]

theorem turn_nontrivial (s : ℝ) (hne : s ≠ 0) (hs : |s| < Real.pi) : turn s ≠ 1 := by
  have sn : Real.sin s ≠ 0 := by
    have hp := Real.sin_pos_of_pos_of_lt_pi (abs_pos.mpr hne) hs
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_neg h, Real.sin_neg] at hp
      exact (neg_pos.mp hp).ne
    rw [abs_of_pos h] at hp
    exact hp.ne'
  intro eq
  have z := congrArg (fun g => fund g 1 0) eq
  change turnMat s 1 0 = (1 : Op F) 1 0 at z
  rw [Matrix.one_apply_ne (by decide : (1 : F) ≠ 0)] at z
  exact Complex.ofReal_ne_zero.mpr sn z

theorem cutPhase_zero (N : Side) (B : Axis → Bool) :
    cutPhase B (0 : Site N) = 0 := by
  simp [cutPhase]

theorem cutPhase_step (N : Side) (hN : 2 ≤ N.val) (B : Axis → Bool) (i : Axis)
    (hi : B i = true) : cutPhase B (step i : Site N) = Real.pi / N.val := by
  letI : Fact (1 < N.val) := ⟨hN⟩
  unfold cutPhase
  rw [Fintype.sum_eq_single i]
  · simp [hi, ZMod.val_one]
  intro j hj
  simp [hj]

/-- At the origin no boundary signs enter this face. The sine profile
vanishes there but has a nonzero neighbor along the chosen L direction. -/
theorem cutPath_face (N : Side) (hN : 2 ≤ N.val) (A B : Axis → Bool)
    (a b i : Axis) (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b) (hi : B i = true) (t : ℝ) :
    corrected (faces A B) (cutPath A B a b t) (0 : Site N) i b =
      turn (t * Real.sin (Real.pi / N.val) / 2) := by
  letI : Fact (1 < N.val) := ⟨hN⟩
  have hz : (0 : Per N) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
  rw [corrected, square_product]
  simp [faces, cutPath, cutProfile, links, hib, hib.symm, hia, hab.symm, hz,
    cutPhase_zero, cutPhase_step N hN B i hi, turn_zero]

theorem cutPath_nonflat (N : Side) (hN : 2 ≤ N.val) (A B : Axis → Bool)
    (a b i : Axis) (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b) (hi : B i = true)
    (t : ℝ) (ht : t ≠ 0) (htp : |t| < Real.pi) :
    corrected (faces A B) (cutPath A B a b t) (0 : Site N) i b ≠ 1 := by
  rw [cutPath_face N hN A B a b i hab hia hib hi t]
  have hn : (1 : ℝ) < N.val := by exact_mod_cast (show 1 < N.val from hN)
  have hs := Real.sin_pos_of_pos_of_lt_pi
    (div_pos Real.pi_pos (zero_lt_one.trans hn)) (div_lt_self Real.pi_pos hn)
  apply turn_nontrivial
  · exact div_ne_zero (mul_ne_zero ht hs.ne') two_ne_zero
  rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu := mul_le_of_le_one_right (abs_nonneg t) (Real.sin_le_one (Real.pi / N.val))
  linarith [Real.pi_pos]

#print axioms turn_sq
#print axioms turn_unitary
#print axioms turn_det
#print axioms turn_fund
#print axioms turn_zero
#print axioms turn_cont
#print axioms cutPath_zero
#print axioms cutPath_cont
#print axioms cutPath_positive
#print axioms cutPath_support
#print axioms cutPath_cap
#print axioms turn_pauli
#print axioms turn_nontrivial
#print axioms cutPhase_zero
#print axioms cutPhase_step
#print axioms cutPath_face
#print axioms cutPath_nonflat
end Actual1655.EvenFlux
