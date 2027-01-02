import Paper.Step02

/-! # Locality in the gauge field with the two-link plaquette bound

The spectral margin used below is for the Hermitian Wilson kernel. The massless
overlap itself may have a kernel. All radii refer to gluino sites. -/

namespace Paper
open Matrix YM.CF YM.CF.Lat
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
attribute [local instance] opCStarAlgebra
variable {N : ℕ+} (cut : Lattice N)

/-- The gap before rounding the allowed plaquette error up to 1/60. -/
theorem wilson_gap (U : GaugeField N) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ x i j, i ≠ j → ‖adjoint (plaquette U x i j)-1‖ ≤ ε) :
    (hermitianWilson cut U ^ 2 - (1-30*ε) • 1).PosSemidef := by
  have p : PlaqBound adjointHom U ε := by
    intro x i j hij
    have r := h x i j hij
    convert r using 3
    change adjoint _ = adjoint _
    congr 1
    simp only [YM.Lattice.square,YM.Lattice.travel,YM.Lattice.Step.pos_read,YM.Lattice.Step.vec_pos,
      YM.Lattice.Step.neg_read,YM.Lattice.Step.vec_neg,mul_one]
    rw [show x+YM.Lattice.step i+YM.Lattice.step j-YM.Lattice.step i=x+YM.Lattice.step j by abel,
      show x+YM.Lattice.step i+YM.Lattice.step j+-YM.Lattice.step i-YM.Lattice.step j=x by abel]
    simp only [plaquette,_root_.mul_inv_rev,mul_assoc]
    rfl
  have a := (frame adjointHom U cut).gap fun i j ij =>
    shiftNear adjointHom U cut i j ij.ne he p
  rw [hermitian_is] at a
  exact Matrix.le_iff.mp a

namespace Overlap

/-- A projection polynomial with k terms has range 2k−1. For k = 0 it is constant. -/
lemma polynomial (k : ℕ) :
    Strict (fun U => approxP (frame (N:=N) adjointHom U cut).H k) (2*k-1) := by
  cases k with
  | zero =>
    simp only [approxP,rsApprox,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero]
    exact (Strict.unit _).scale _
  | succ k =>
    have hr := Hlocal adjointHom cut
    have hs : Strict (fun U => slack (frame adjointHom U cut).H) 2 := by
      have t := (Strict.unit _).sb ((hr.powers 2).scale (1/256))
      rw [mul_one] at t
      exact t
    have ht (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
        Strict (fun U => rsTerm (frame adjointHom U cut).H i) (k*2) := by
      apply ((hs.powers i).scale (SignScalar.c i)).weak
      exact Nat.mul_le_mul_right 2 (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rw [show 2*(k+1)-1 = 1+k*2 by omega]
    exact ((Strict.unit _).plus ((hr.scale _).times (Strict.collection _ _ ht))).scale _

variable {U V : GaugeField N}

private lemma regular (h : ∀ x i j, i ≠ j → ‖adjoint (plaquette U x i j)-1‖ ≤ 1/125) :
    Regular U := fun x i j hij => (h x i j hij).trans (by norm_num)

/-- The projector tail with the actual Wilson norm bound 13 and squared gap 19/25. -/
lemma tail (h : ∀ x i j, i ≠ j → ‖adjoint (plaquette U x i j)-1‖ ≤ 1/125)
    (p q : Component N) (k : ℕ) :
    ‖projector (frame adjointHom U cut).H p q - approxP (frame adjointHom U cut).H k p q‖ ≤
      2600/19*(6381/6400:ℝ)^k := by
  let A := (frame adjointHom U cut).H
  have safe : Safe A := band adjointHom U cut (plaq_regular U (regular h))
  have lower : (19/25:ℝ) • (1 : FieldOp N) ≤ A^2 := by
    change _ ≤ (frame adjointHom U cut).H ^ 2
    rw [hermitian_is,show (19/25:ℝ) = 1-30*(1/125) by norm_num]
    exact Matrix.le_iff.mpr (wilson_gap cut U (by norm_num) h)
  have rate : ‖slack A‖ ≤ (6381/6400:ℝ) := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num) safe.slack_nn).mpr
    rw [Algebra.algebraMap_eq_smul_one]
    unfold slack
    calc
      _ ≤ (1:FieldOp N) - (1/256:ℝ) • ((19/25:ℝ) • (1:FieldOp N)) :=
        sub_le_sub_left (smul_le_smul_of_nonneg_left lower (by norm_num)) _
      _ = _ := by module
  refine (norm_entry (projector A - approxP A k) p q).trans ?_
  refine (projector_tail k rate (by norm_num)).trans ?_
  have b : ‖A‖ ≤ 13 := (frame adjointHom U cut).bounded
  calc
    _ ≤ 13/32 * ((6381/6400:ℝ)^k * (1-6381/6400)⁻¹) :=
      mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
    _ = _ := by ring

/-- Exponential decay of the massless operator on the two-link plaquette domain. -/
theorem decay (h : ∀ x i j, i ≠ j → ‖adjoint (plaquette U x i j)-1‖ ≤ 1/125)
    (p q : Component N) :
    ‖overlap cut U p q‖ ≤ 2600/19*(6381/6400:ℝ)^(distance p.1 q.1/2) := by
  by_cases d : distance p.1 q.1 = 0
  · rw [d, Nat.zero_div, pow_zero,mul_one]
    exact (entry_near cut U (regular h) p q).trans (by norm_num)
  let k := distance p.1 q.1/2
  have eq : p.1 ≠ q.1 := by
    intro e
    exact d (by simp [distance,e])
  have z : ((1/2:ℝ)•(1-onSpin gammaFive) : FieldOp N) p q=0 := by
    have ne : p≠q := fun e => eq (by rw [e])
    simp [onSpin,eq,Matrix.one_apply_ne ne]
  rw [← overlap_is cut U (regular h),overlap_split,Matrix.add_apply,z,zero_add,chirality_mul]
  have t := tail cut h p q k
  have r : 2*k-1 < YM.Lattice.separation p.1 q.1 := by
    change 2*k-1 < distance p.1 q.1
    omega
  rw [(polynomial cut k).stops U p q r, sub_zero] at t
  exact t

/-- If both endpoints of each link in the row ball see identical transport,
the change of every matrix entry costs at most two tails. -/
theorem change_outside (h : ∀ x i j, i ≠ j → ‖adjoint (plaquette U x i j)-1‖ ≤ 1/125)
    (h' : ∀ x i j, i ≠ j → ‖adjoint (plaquette V x i j)-1‖ ≤ 1/125)
    (p q : Component N) (k : ℕ)
    (agree : ∀ (x : Lattice N) i, distance p.1 x ≤ 2*k-1 →
      distance p.1 (x+unitStep i) ≤ 2*k-1 → U (x,i) = V (x,i)) :
    ‖overlap cut U p q - overlap cut V p q‖ ≤ 5200/19*(6381/6400:ℝ)^k := by
  have a := (polynomial cut k).localU p q U V (fun e => agree e.1 e.2)
  rw [← overlap_is cut U (regular h),← overlap_is cut V (regular h'),← Matrix.sub_apply,
    overlap_split,overlap_split,add_sub_add_left_eq_sub,← mul_sub,chirality_mul,Matrix.sub_apply]
  have u := tail cut h p q k
  have v := tail cut h' p q k
  dsimp only at a
  rw [a] at u
  have two := (norm_sub_le _ _).trans (add_le_add u v)
  rw [sub_sub_sub_cancel_right] at two
  exact two.trans (le_of_eq (by ring))

end Overlap
end
end Paper
