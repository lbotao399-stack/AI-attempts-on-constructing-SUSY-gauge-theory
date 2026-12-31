import ChargeLimit.WardBalance
import ChargeLimit.WardDifference

/-! Smear the exact lattice Ward law. All profiles are permitted
and the normalization is precisely the target expectation. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}
variable {J : Current N}

def flux (β : ℝ) (c : SU2 → ℝ) (α : Fin 4) (J : Current N) (O : Observable N)
    (f : Lattice N → ℂ) :=
  ∑ μ, ∑ p, drop f μ p * pair β c O (J p μ α)

def defect (β : ℝ) (hc : IsCutoff c) (α : Fin 4) (J : Current N) (O : Observable N)
    (f : Lattice N → ℂ) :=
  ∑ p, f p * pair β c O (remainder β hc J p α)

theorem profile (ho : Smooth O) (hj : Admissible J) (β : ℝ) (hc : IsCutoff c)
    (α : Fin 4) (f : Lattice N → ℂ) :
    (∑ p, f p * expectation β c (variation β p α O)) =
      (β/4:ℂ) * flux β c α J O f + defect β hc α J O f := by
  have h (p) := (balance ho hj β hc p α).2
  simp only [h,mul_add,Finset.sum_add_distrib,defect]
  apply congrArg (· + _)
  rw [flux,← difference f (fun p μ => pair β c O (J p μ α)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem ward (hz : Graded Z) (hj : Admissible J) (β : ℝ) (hc : IsCutoff c)
    (α : Fin 4) (l : Fin k → Paper.Field) (x : Fin k → Lattice N) (f : Lattice N → ℂ) :
    (∑ i, f (x i) * contact β c α Z l x i) =
      (β/4:ℂ) * flux β c α J (letters Z l x) f + defect β hc α J (letters Z l x) f := by
  rw [← profile_contacts hz β hc,profile (smooth_letters Z l x) hj β hc]

theorem constant (hz : Graded Z) (hj : Admissible J) (β : ℝ) (hc : IsCutoff c)
    (α : Fin 4) (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    (∑ i, contact β c α Z l x i) =
      ∑ p, pair β c (letters Z l x) (remainder β hc J p α) := by
  simpa [flux,drop,defect] using ward hz hj β hc α l x (fun _ => 1)

theorem disjoint (hz : Graded Z) (hj : Admissible J) (β : ℝ) (hc : IsCutoff c)
    (α : Fin 4) (l : Fin k → Paper.Field) {f : Lattice N → ℂ} (hf : ∀ i, f (x i) = 0) :
    defect β hc α J (letters Z l x) f = -(β/4:ℂ) * flux β c α J (letters Z l x) f := by
  have h := ward hz hj β hc α l x f
  simp only [hf,zero_mul,Finset.sum_const_zero] at h
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h.symm)

end ChargeLimit.LatticeWard
