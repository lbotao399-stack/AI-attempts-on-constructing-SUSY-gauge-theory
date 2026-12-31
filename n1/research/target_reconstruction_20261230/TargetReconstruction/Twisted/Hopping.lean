import TargetReconstruction.Twisted.Defs

/-! Following Paper/Step02.lean and Paper/Positivity.lean, we absorb the seam
in the links and express the periodic overlap as the average of two unitaries. -/

noncomputable section
namespace TargetReconstruction
open Matrix Paper YM.CF YM.CF.Lat
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra

private def signedAdjoint : SU2 × ℤˣ →* UNI (Fin 3) where
  toFun p := ⟨(p.2.val : ℤ) • adjoint p.1, by
    obtain ⟨g,s⟩ := p
    have a := (adjointHom g).property
    change adjoint g ∈ unitary _ at a
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using a
    · simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
      exact ⟨by rw [star_neg, neg_mul_neg]; exact a.1,
        by rw [star_neg, neg_mul_neg]; exact a.2⟩⟩
  map_one' := Subtype.ext (by change (1 : ℤ) • adjoint 1 = 1; rw [one_smul, adjoint_one])
  map_mul' p q := Subtype.ext (by
    change (p.2.val * q.2.val) • adjoint (p.1 * q.1) =
      (p.2.val • adjoint p.1) * (q.2.val • adjoint q.1)
    rw [adjoint_mul, smul_mul_assoc, mul_smul_comm, mul_smul])

variable {N : ℕ+} (U : GaugeField N)

private def signedLinks : RLink N (SU2 × ℤˣ) :=
  fun p => (U p, if p.1 p.2 = 0 then -1 else 1)

private lemma signed_bound (h : Paper.Regular U) : PlaqBound signedAdjoint (signedLinks U) (1/60) := by
  intro x i j hij
  have sq : YM.Lattice.travel (signedLinks U) x (YM.Lattice.square i j) =
      (plaquette U x i j, 1) := by
    simp only [YM.Lattice.square, YM.Lattice.travel, YM.Lattice.Step.pos_read,
      YM.Lattice.Step.vec_pos, YM.Lattice.Step.neg_read, YM.Lattice.Step.vec_neg, mul_one]
    rw [show x + YM.Lattice.step i + YM.Lattice.step j - YM.Lattice.step i =
          x + YM.Lattice.step j by abel,
        show x + YM.Lattice.step i + YM.Lattice.step j + -YM.Lattice.step i -
          YM.Lattice.step j = x by abel]
    apply Prod.ext
    · simp only [Prod.fst_mul, Prod.fst_inv, signedLinks, plaquette, _root_.mul_inv_rev, mul_assoc]
      rfl
    · simp [signedLinks, YM.Lattice.step, hij, Ne.symm hij]
      split_ifs <;> simp
  rw [sq]
  change ‖(1 : ℤ) • adjoint (plaquette U x i j) - 1‖ ≤ _
  rw [one_smul]
  exact h x i j hij

private lemma periodic_shift (i : Fin 4) :
    shift signedAdjoint (signedLinks U) 0 i = periodicHopping U i := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  change (if x + unitStep i = y then
    seam 0 x i * ((1 : Op SpinIdx) s t * ((if x i = 0 then (-1 : ℤˣ) else 1).val •
      adjoint (U (x,i))) a b) else 0) = if x + unitStep i = y then _ else 0
  by_cases e : x i = 0 <;> simp [seam, e]

lemma spin_periodicHopping (A : Op SpinIdx) (i : Fin 4) :
    onSpin A * periodicHopping U i = periodicHopping U i * onSpin A := by
  rw [← spin_is, ← periodic_shift]
  exact spin_shift signedAdjoint (signedLinks U) 0 A i

private lemma periodic_safe (h : Paper.Regular U) :
    Safe (onSpin gammaFive * periodicWilson U) := by
  have e : (frame signedAdjoint (signedLinks U) 0).H0 = periodicWilson U := by
    unfold WilsonFrame.H0 periodicWilson WilsonFrame.inc WilsonFrame.lap WilsonFrame.diff
    let T := shift signedAdjoint (signedLinks U) 0
    change -1 + ∑ i, (1 - (1/2:ℝ) • (T i + star (T i)) +
      spin N (Fin 3) (gammaOp i) * ((1/2:ℝ) • (T i - star (T i)))) = _
    simp only [T, periodic_shift, spin_is]
    rfl
  have s := band signedAdjoint (signedLinks U) 0 (signed_bound U h)
  unfold WilsonFrame.H at s
  rw [e] at s
  change Safe (spin N (Fin 3) grading * periodicWilson U) at s
  rw [spin_is] at s
  exact s

lemma periodic_self (h : Paper.Regular U) :
    IsSelfAdjoint (onSpin gammaFive * periodicWilson U) := (periodic_safe U h).self

lemma periodic_form (h : Paper.Regular U) : ∃ V : FieldOp N, star V * V = 1 ∧ V * star V = 1 ∧
    periodicOverlap U = (1/2:ℝ) • (1 + V) := by
  have s := periodic_safe U h
  have a := s.polar_square
  have b : star _ = _ := s.polar_star
  rw [polarity_is s] at a b
  have c : star (onSpin (N:=N) gammaFive) = onSpin gammaFive := by
    rw [← spin_is, spin_adj]
    congr 1
    exact gradingAdj
  have d : onSpin (N:=N) gammaFive * onSpin gammaFive = 1 := by
    rw [Paper.spin_mul, five_sq, Paper.spin_one]
  refine ⟨_, ?_, ?_, rfl⟩
  · rw [star_mul, b, c, mul_assoc, ← mul_assoc (onSpin gammaFive), d, one_mul, a]
  · rw [star_mul, b, c, mul_assoc, ← mul_assoc (cfc _ _), a, one_mul, d]

end TargetReconstruction
