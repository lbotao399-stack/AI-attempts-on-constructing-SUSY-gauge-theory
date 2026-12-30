import JetDefs

/-! Exact sine and cosine modes of the flat, signed Wilson operator.
The site normalization is retained in every column. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def jetStep (N : Side) (l : Label) (i : Axis) : ℝ :=
  if i ∈ blockL l then cutTheta N else 0

theorem winding_step (u : Per N) :
    (((u + 1).val : ℝ)) = (u.val : ℝ) + 1 - (if u = -1 then (N.val : ℝ) else 0) := by
  have val : (u + 1).val = (u.val + 1) % N.val := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  have top : u.val + 1 ≤ N.val := ZMod.val_lt _
  rcases top.eq_or_lt with h|h
  · rw [h,Nat.mod_self] at val
    have e : u = -1 := eq_neg_iff_add_eq_zero.mpr ((ZMod.val_eq_zero _).mp val)
    rw [if_pos e,val,← Nat.cast_one (R:=ℝ),← Nat.cast_add,h]
    simp
  rw [Nat.mod_eq_of_lt h] at val
  have e : u ≠ -1 := by
    intro e
    rw [eq_neg_iff_add_eq_zero.mp e,ZMod.val_zero] at val
    omega
  rw [if_neg e,val,Nat.cast_add,Nat.cast_one,sub_zero]

theorem jetPhase_step (l : Label) (x : Site N) (i : Axis) :
    cutPhase (sideL l) (x + step i) =
      cutPhase (sideL l) x + jetStep N l i -
        (if i ∈ blockL l ∧ x i = -1 then Real.pi else 0) := by
  let v (y : Site N) (j : Axis) := if sideL l j then ((y j).val : ℝ) else 0
  have rest : ∑ j ∈ Finset.univ.erase i, v (x + step i) j =
      ∑ j ∈ Finset.univ.erase i, v x j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [v,(Finset.mem_erase.mp hj).1]
  change cutTheta N * (∑ j, v (x+step i) j) = cutTheta N * (∑ j, v x j) + _ - _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (v x) (Finset.mem_univ i),rest]
  have per : cutTheta N * N.val = Real.pi := div_mul_cancel₀ _ (nPos N).ne'
  by_cases hi : i ∈ blockL l
  · simp only [v,show sideL l i = true from decide_eq_true hi,if_true,Pi.add_apply,step_apply,winding_step,
      jetStep,hi,true_and]
    split <;> first | ring1 | linear_combination -per
  simp [v,sideL,hi,jetStep]

theorem jet_sign_phase (l : Label) (x : Site N) (i : Axis) :
    mix (sideL l) x i * (Real.cos (cutPhase (sideL l) (x+step i)) : ℂ) =
        Real.cos (cutPhase (sideL l) x + jetStep N l i) ∧
    mix (sideL l) x i * (Real.sin (cutPhase (sideL l) (x+step i)) : ℂ) =
        Real.sin (cutPhase (sideL l) x + jetStep N l i) := by
  rw [jetPhase_step]
  by_cases hi : i ∈ blockL l <;> by_cases hw : x i = -1 <;>
    simp [mix,sideL,seam,anticut,hi,hw,Real.cos_sub_pi,Real.sin_sub_pi,
      -Complex.ofReal_cos,-Complex.ofReal_sin]

abbrev jetFrame (N : Side) (l : Label) := rotated axes (curve N l 0)

theorem jet_action (N : Side) (l : Label) :
    acts (curve N l 0) (0,0) (sideL l) := by
  rw [curve,cutPath_zero]
  have h : sideL l = effective (sideR l) (sideL l) 0 :=
    funext fun i => (cut_effective_x (blockL l) i).symm
  have ha := effective_action N (sideR l) (sideL l) (0,0)
  exact (congrArg (acts (links (N:=N) (sideR l) (sideL l)) (0,0)) h).mpr ha

theorem jetWave_forward (N : Side) (l : Label) (M Q : Op SpinIdx) (i : Axis) :
    (jetFrame N l).T i * jetWave N l M Q =
      Real.cos (jetStep N l i) • jetWave N l M Q +
      Real.sin (jetStep N l i) • jetWave N l Q (-M) := by
  change shift (rotateMatter axes) (curve N l 0) (anticut N) i * jetWave N l M Q = _
  ext ⟨x,b,c⟩ j
  rw [shift,rowBlock]
  simp [hop,color,Fintype.sum_prod_type,jetWave,Matrix.one_apply,ite_mul,mul_ite,
    jet_action N l x i c,Complex.real_smul,-Complex.ofReal_cos,-Complex.ofReal_sin]

  by_cases h : c = (0,0)
  · simp only [if_pos h]
    rw [show advance i x = x+step i from rfl,mul_left_comm,mul_add (mix _ _ _),
      ← mul_assoc (mix _ _ _), ← mul_assoc (mix _ _ _), (jet_sign_phase l x i).1,
      (jet_sign_phase l x i).2,Real.sin_add,Real.cos_add]
    simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  simp [h]

theorem jetWave_spin (N : Side) (l : Label) (M Q H : Op SpinIdx) :
    spin N Slot H * jetWave N l M Q = jetWave N l (H * M) (H * Q) := by
  ext ⟨x,b,c⟩ j
  rw [spin,rowBlock]
  by_cases h : c = (0,0)
  · subst c
    simp [Fintype.sum_prod_type,jetWave,ite_mul,mul_ite,Matrix.mul_apply,Complex.real_smul,
      Finset.mul_sum,mul_add,Finset.sum_add_distrib,Matrix.one_apply]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  simp [Fintype.sum_prod_type,jetWave,mul_ite,h]

theorem jetWave_neg (N : Side) (l : Label) (M Q : Op SpinIdx) :
    jetWave N l (-M) (-Q) = -jetWave N l M Q := by
  ext ⟨x,b,c⟩ j
  by_cases h : c = (0,0) <;> simp [jetWave,h,Complex.real_smul]
  ring

theorem jetWave_backward (N : Side) (l : Label) (M Q : Op SpinIdx) (i : Axis) :
    star ((jetFrame N l).T i) * jetWave N l M Q =
      Real.cos (jetStep N l i) • jetWave N l M Q -
      Real.sin (jetStep N l i) • jetWave N l Q (-M) := by
  let T := (jetFrame N l).T i
  let c := Real.cos (jetStep N l i)
  let s := Real.sin (jetStep N l i)
  let Y := jetWave N l M Q
  let Z := jetWave N l Q (-M)
  have f : T * Y = c • Y + s • Z := jetWave_forward N l M Q i
  have g : T * Z = c • Z + s • (-Y) := by
    rw [show Z = jetWave N l Q (-M) from rfl,show T = (jetFrame N l).T i from rfl,
      jetWave_forward,jetWave_neg]
  have eq : T * (c • Y - s • Z) = Y := by
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,f,g]
    calc
      _ = (c^2+s^2) • Y := by module
      _ = Y := by rw [show c^2+s^2 = 1 from Real.cos_sq_add_sin_sq _,one_smul]
  have e := congrArg (fun W : Plane N => star T * W) eq.symm
  rw [← Matrix.mul_assoc,show star T * T = 1 from ((jetFrame N l).shiftU i).1,
    Matrix.one_mul] at e
  exact e

theorem jetWave_lap (N : Side) (l : Label) (M Q : Op SpinIdx) (i : Axis) :
    (jetFrame N l).lap i * jetWave N l M Q =
      (1 - Real.cos (jetStep N l i)) • jetWave N l M Q := by
  rw [WilsonFrame.lap,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.add_mul,
    jetWave_forward,jetWave_backward]
  module

theorem jetWave_diff (N : Side) (l : Label) (M Q : Op SpinIdx) (i : Axis) :
    (jetFrame N l).diff i * jetWave N l M Q =
      Real.sin (jetStep N l i) • jetWave N l Q (-M) := by
  rw [WilsonFrame.diff,Matrix.smul_mul,Matrix.sub_mul,jetWave_forward,jetWave_backward]
  module

theorem jetSpin_sum (N : Side) (l : Label) :
    (∑ i, Real.sin (jetStep N l i) • (jetFrame N l).gamma i) =
    spin N Slot (cutG N (blockL l)) := by
  have each (i : Axis) :
      Real.sin (jetStep N l i) • (jetFrame N l).gamma i =
      if i ∈ blockL l then Real.sin (cutTheta N) • spin N Slot (gammaOp i) else 0 := by
    by_cases h : i ∈ blockL l
    · rw [jetStep,if_pos h,if_pos h]
      rfl
    simp [jetStep,h]
  simp only [each,Finset.sum_ite_mem,Finset.univ_inter]
  ext ⟨x,b,c⟩ ⟨y,j,d⟩
  by_cases h : x = y
  · subst y
    simp [Matrix.sum_apply,spin,jump,cutG,Finset.sum_mul,mul_assoc]
  simp [Matrix.sum_apply,spin,jump,h]

theorem jetLap_sum (N : Side) (l : Label) (M Q : Op SpinIdx) :
    -(jetWave N l M Q) + (∑ i, (jetFrame N l).lap i * jetWave N l M Q) =
      cutW N (blockL l) • jetWave N l M Q := by
  have each (i : Axis) :
      (jetFrame N l).lap i * jetWave N l M Q =
      if i ∈ blockL l then (1 - Real.cos (cutTheta N)) • jetWave N l M Q else 0 := by
    rw [jetWave_lap]
    by_cases h : i ∈ blockL l <;> simp [jetStep,h]
  simp only [each,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,cutW,
    add_smul,neg_one_smul,← smul_smul,Nat.cast_smul_eq_nsmul]

theorem jetDiff_sum (N : Side) (l : Label) (M Q : Op SpinIdx) :
    (∑ i, ((jetFrame N l).gamma i * (jetFrame N l).diff i) * jetWave N l M Q) =
      jetWave N l (cutG N (blockL l) * Q) (-(cutG N (blockL l) * M)) := by
  simp only [Matrix.mul_assoc,jetWave_diff,Matrix.mul_smul]
  rw [← Matrix.mul_neg,← jetWave_spin,← jetSpin_sum,Matrix.sum_mul]
  simp only [Matrix.smul_mul]

theorem jetWave_flat (N : Side) (l : Label) (M Q : Op SpinIdx) :
    jetA N l 0 * jetWave N l M Q =
      cutW N (blockL l) • jetWave N l M Q +
        jetWave N l (cutG N (blockL l) * Q) (-(cutG N (blockL l) * M)) := by
  change (jetFrame N l).H0 * jetWave N l M Q = _
  simp only [WilsonFrame.H0,Matrix.add_mul,Matrix.neg_mul,Matrix.one_mul,Matrix.sum_mul,
    WilsonFrame.inc,Finset.sum_add_distrib,← add_assoc,jetLap_sum,jetDiff_sum]

theorem jetWave_star_flat (N : Side) (l : Label) (M Q : Op SpinIdx) :
    star (jetA N l 0) * jetWave N l M Q =
      cutW N (blockL l) • jetWave N l M Q -
        jetWave N l (cutG N (blockL l) * Q) (-(cutG N (blockL l) * M)) := by
  change star (jetFrame N l).H0 * jetWave N l M Q = _
  simp only [WilsonFrame.H0,star_add,star_neg,star_one,star_sum,WilsonFrame.star_inc,
    Matrix.add_mul,Matrix.neg_mul,Matrix.one_mul,Matrix.sum_mul,Matrix.sub_mul,
    Finset.sum_sub_distrib,← add_sub_assoc,jetLap_sum,jetDiff_sum]

theorem jetWave_smul (N : Side) (l : Label) (M Q : Op SpinIdx) (a : ℝ) :
    jetWave N l (a • M) (a • Q) = a • jetWave N l M Q := by
  ext ⟨x,b,c⟩ j
  by_cases h : c = (0,0) <;> simp [jetWave,h,Complex.real_smul]
  ring

theorem jetWave_twice (N : Side) (l : Label) (M Q : Op SpinIdx) :
    let G := cutG N (blockL l)
    jetWave N l (G * (-(G * M))) (-(G * (G * Q))) =
      -((cutR N (blockL l) ^ 2 - cutW N (blockL l) ^ 2) • jetWave N l M Q) := by
  dsimp only
  rw [Matrix.mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,cutG_square,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.one_mul,jetWave_neg,jetWave_smul,
    cutR,Real.sq_sqrt (by positivity),add_sub_cancel_left]

theorem flat_AY (N : Side) (l : Label) :
    jetA N l 0 * jetY N l = cutW N (blockL l) • jetY N l + jetZ N l :=
  jetWave_flat N l (gammaOp (axisA l)) (gammaOp (axisB l))

theorem flat_star_AY (N : Side) (l : Label) :
    star (jetA N l 0) * jetY N l = cutW N (blockL l) • jetY N l - jetZ N l :=
  jetWave_star_flat N l (gammaOp (axisA l)) (gammaOp (axisB l))

theorem flat_AZ (N : Side) (l : Label) :
    jetA N l 0 * jetZ N l = cutW N (blockL l) • jetZ N l -
      (cutR N (blockL l) ^ 2 - cutW N (blockL l) ^ 2) • jetY N l := by
  rw [jetZ,jetWave_flat,jetWave_twice,jetY,← sub_eq_add_neg]

theorem flat_star_AZ (N : Side) (l : Label) :
    star (jetA N l 0) * jetZ N l = cutW N (blockL l) • jetZ N l +
      (cutR N (blockL l) ^ 2 - cutW N (blockL l) ^ 2) • jetY N l := by
  rw [jetZ,jetWave_star_flat,jetWave_twice,jetY,sub_neg_eq_add]

#print axioms winding_step
#print axioms jetPhase_step
#print axioms jet_sign_phase
#print axioms jet_action
#print axioms jetWave_forward
#print axioms jetWave_spin
#print axioms jetWave_neg
#print axioms jetWave_backward
#print axioms jetWave_lap
#print axioms jetWave_diff
#print axioms jetSpin_sum
#print axioms jetLap_sum
#print axioms jetDiff_sum
#print axioms jetWave_flat
#print axioms jetWave_star_flat
#print axioms jetWave_smul
#print axioms jetWave_twice
#print axioms flat_AY
#print axioms flat_star_AY
#print axioms flat_AZ
#print axioms flat_star_AZ
end Actual1655.EvenFlux
