import ChargeLimit.ScalarSource
import ChargeLimit.MinorBilinear

/-! Identify the scalar source with the sum of both literal chiral
bilinears, restoring the six-unit subtraction in each one. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

variable {N : ℕ+} {A : FieldOp N} {cut : Lattice N} {V : GaugeField N}

lemma projectors :
    Minor.bilinearMatrix true + Minor.bilinearMatrix false = chargeConj := by
  unfold Minor.bilinearMatrix
  rw [← Matrix.mul_add,← smul_add]
  simp only [ite_true,Bool.false_eq_true,ite_false,one_smul,neg_one_smul,
    add_add_add_comm (1 : Matrix (Fin 4) (Fin 4) ℂ) gammaFive,add_neg_cancel,add_zero]
  rw [← two_smul ℂ,smul_smul]
  norm_num

lemma local_pair (x : Lattice N) :
    plainBilinear x true + plainBilinear x false =
      ∑ s, ∑ t, ∑ a, chargeConj s t • (gluino (x,s,a) * gluino (x,t,a)) := by
  simp only [plainBilinear,← Finset.sum_add_distrib,← add_smul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ =>
    M s t • (gluino (x,s,a) * gluino (x,t,a))) projectors

lemma local_sum (x : Lattice N) (s : Fin 4) (a : Fin 3) :
    (∑ q, Contact.C N (x,s,a) q • (gen (x,s,a) * gen q)) =
      ∑ t, chargeConj s t • (gluino (x,s,a) * gluino (x,t,a)) := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [Contact.C,onSpin]
      rfl
    · intro b _ h
      simp [Contact.C,onSpin,Matrix.one_apply,Ne.symm h]
    simp
  · intro y _ h
    simp [Contact.C,onSpin,Ne.symm h]
  simp

theorem plain (N : ℕ+) :
    scalar N = (1/2:ℂ) • ∑ x : Lattice N, (plainBilinear x true + plainBilinear x false) := by
  rw [scalar,form,Fintype.sum_prod_type]
  apply congrArg ((1/2:ℂ) • ·)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [local_pair,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [local_sum]
  rw [Finset.sum_comm]

theorem literal (U : GaugeField (N*2)) :
    scalar N = (1/2:ℂ) • ∑ x : Lattice N,
      (latticeField x U (.bilinear true) + latticeField x U (.bilinear false) + 12 • 1) := by
  rw [plain]
  apply congrArg ((1/2:ℂ) • ·)
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = plainBilinear x true - 6 • 1 + (plainBilinear x false - 6 • 1) + 12 • 1
  abel

end ChargeLimit.ScalarMass
