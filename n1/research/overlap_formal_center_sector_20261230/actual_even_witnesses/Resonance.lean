import EvenAnchor

/-! One completely periodic color and two with at least one antiperiodic
direction. The zero Fourier coefficient of the periodic color identifies
the entire kernel with the four-dimensional spin space. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem periodic_zero (s : Axis → Bool) (hp : ∀ i, s i = false) (k : Site N) :
    mixedMomentum s k = 0 ↔ k = 0 := by
  constructor
  · intro h
    funext i
    apply phase_inj
    have a := congrFun h i
    simp only [mixedMomentum,hp,Bool.false_eq_true,if_false,Pi.zero_apply] at a
    have e := periodic_phase k i
    rw [a,show phase 0 = 1 by simp [phase],periodicPhase] at e
    change phase (pm k i) = phase (pm (0 : Site N) i)
    have d := congrArg (fun z => phase (pm (0 : Site N) i) * z) e
    rw [mul_one,← mul_assoc,phase_one,one_mul] at d
    exact d.symm
  · rintro rfl
    funext i
    simp only [mixedMomentum,hp,Bool.false_eq_true,if_false,Pi.zero_apply,periodicPhase]
    rw [mul_comm,phase_one,Complex.arg_one]

theorem zero_symbol : (atom 0).overlap = 0 := by
  let W := atom 0
  have split : W.chir * W.overlap = W.plus + projector W.H - 1 := by
    rw [WilsonFrame.overlap,Algebra.mul_smul_comm,mul_add,mul_one,
        ← mul_assoc W.chir W.chir,W.chirSq,one_mul,WilsonFrame.plus,projector]
    module
  rw [show projector W.H = 1 - W.plus from BZ.origin.1,add_sub_cancel,sub_self] at split
  have e := congrArg (fun Y => W.chir * Y) split
  rwa [← mul_assoc,W.chirSq,one_mul,mul_zero] at e

theorem unit_column (a : Slot) (F : UNI (Site N)) (k : Site N) :
    (column a F k)ᴴ * column a F k = 1 := by
  ext j l
  have e : ∑ x, star (F.val x k) * F.val x k = 1 := by
    have h := congrArg (fun M : Op (Site N) => M k k) F.property.1
    simpa [Matrix.mul_apply,Matrix.star_apply] using h
  simp [Matrix.mul_apply,Model,Tx,Fintype.sum_prod_type,column,Matrix.one_apply,
    ite_mul,mul_ite,apply_ite star]
  split
  · subst l
    simpa using e
  · rw [if_neg (show j ≠ l from Ne.symm (by assumption))]

theorem resonance_frame (N : Side) (A B : Axis → Bool) (c : Sheet)
    (hp : ∀ i, effective A B c i = false)
    (other : ∀ d, d ≠ c → ∃ i, effective A B d i = true) :
    let D := (rotated axes (links (N:=N) A B)).overlap
    let X := fiber (0,c) (effective A B c) (0 : Site N)
    Xᴴ * X = 1 ∧ D * X = 0 ∧ Xᴴ * D = 0 ∧
    (∀ v, D *ᵥ v = 0 → Xᴴ *ᵥ v = 0 → v = 0) := by
  let U := links (N:=N) A B
  let D := (rotated axes U).overlap
  let a : Slot := (0,c)
  let s := effective A B c
  let X := fiber a s (0 : Site N)
  have h : acts U a s := effective_action N A B a
  have cap : PlaqBound matter U (1/60) := links_cap N A B
  have dx : D * X = 0 := by
    have e := across_overlap _ _ _ (pauli_safe U cap) (atom_safe _)
      (fiber_H U a s h (0 : Site N)) (column_spin a (mixedF N s) 0 grading)
    rw [(periodic_zero s hp 0).mpr rfl,zero_symbol,Matrix.mul_zero] at e
    exact e
  have xd : Xᴴ * D = 0 := by
    have e := read_overlap _ _ _ (pauli_safe U cap) (atom_safe _)
      (fiber_H U a s h (0 : Site N)) (column_spin a (mixedF N s) 0 grading)
    rw [(periodic_zero s hp 0).mpr rfl,zero_symbol,Matrix.zero_mul] at e
    exact e.symm
  refine ⟨unit_column a (mixedF N s) 0,dx,xd,?_⟩
  intro v hd hv
  funext ⟨x,j,(t,d)⟩
  by_cases eq : d = c
  · subst d
    have teq : t = 0 := Subsingleton.elim _ _
    subst t
    apply complete_color a (mixedF N s) v _ x j
    intro k
    by_cases z : k = 0
    · subst k
      exact hv
    exact no_mode U cap a s h k (mt (periodic_zero s hp k).mp z) v hd
  exact no_color U cap (t,d) _ (effective_action N A B (t,d)) (other d eq) v hd x j

theorem one_resonance (N : Side) (A B : Axis → Bool) (c : Sheet)
    (hp : ∀ i, effective A B c i = false)
    (other : ∀ d, d ≠ c → ∃ i, effective A B d i = true) :
    kernelDim (links (N:=N) A B) 0 = 4 := by
  let U := links (N:=N) A B
  let D := (rotated axes U).overlap
  let K := LinearMap.ker (Matrix.mulVecLin D)
  let X := fiber (0,c) (effective A B c) (0 : Site N)
  obtain ⟨unit,dx,_,total⟩ := resonance_frame N A B c hp other
  let read : K →ₗ[ℂ] (SpinIdx → ℂ) := (Matrix.mulVecLin Xᴴ).comp K.subtype
  have inj : Function.Injective read := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    exact Subtype.ext (total v.val v.property hv)
  have surj : Function.Surjective read := by
    intro w
    have hk : X *ᵥ w ∈ K := by
      change D *ᵥ X *ᵥ w = 0
      rw [Matrix.mulVec_mulVec,dx,Matrix.zero_mulVec]
    refine ⟨⟨X *ᵥ w,hk⟩,?_⟩
    change Xᴴ *ᵥ X *ᵥ w = w
    rw [Matrix.mulVec_mulVec,unit,
      Matrix.one_mulVec]
  rw [kernelDim,zero_smul,sub_zero]
  change Module.finrank ℂ K = 4
  rw [(LinearEquiv.ofBijective read ⟨inj,surj⟩).finrank_eq]
  simp [SpinIdx]

#print axioms periodic_zero
#print axioms zero_symbol
#print axioms unit_column
#print axioms resonance_frame
#print axioms one_resonance
end Actual1655.EvenFlux
