import WilsonCompare.Distance

/-! Normalize any nonzero two by two matrix whose adjugate is its star. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
namespace AffineLinks

def QuaternionForm (A : Mat2) : Prop := star A = A.adjugate

theorem linear (A B : Mat2) (s t : ℝ) (a : QuaternionForm A) (b : QuaternionForm B) :
    QuaternionForm (s • A + t • B) := by
  unfold QuaternionForm at *
  rw [star_add,star_smul,star_smul,star_trivial s,star_trivial t,a,b]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> abel

theorem rescale (A : Mat2) (s : ℝ) (a : QuaternionForm A) :
    QuaternionForm (s • A) := by
  simpa using linear A A s 0 a a

theorem special (A : Mat2) (a : QuaternionForm A) (b : star A * A = 1) :
    A.det = 1 := by
  rw [a,Matrix.adjugate_mul] at b
  have z := congrArg (fun T : Mat2 => T 0 0) b
  simpa using z

def element (A : Mat2) (a : QuaternionForm A) (b : star A * A = 1) : SU2 :=
  ⟨⟨A,b,Matrix.mul_eq_one_comm.mp b⟩,special A a b⟩

theorem element_eq (A : Mat2) (a : QuaternionForm A) (b : star A * A = 1) :
    fundamental (element A a b) = A := rfl

theorem scale_unit (A : Mat2) {r : ℝ} (h : 0 < r)
    (e : star A * A = (r*r) • (1:Mat2)) :
    star (r⁻¹ • A) * (r⁻¹ • A) = 1 := by
  rw [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,e,smul_smul,smul_smul]
  rw [show r⁻¹*r⁻¹*(r*r)=1 by field_simp,one_smul]

theorem exists_unit (A : Mat2) (a : QuaternionForm A) {r : ℝ} (h : 0 < r)
    (e : star A * A = (r*r) • (1:Mat2)) :
    ∃ g : SU2, A = r • fundamental g := by
  refine ⟨element _ (rescale A _ a) (scale_unit A h e),?_⟩
  rw [element_eq,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

end AffineLinks

#print axioms AffineLinks.linear
#print axioms AffineLinks.rescale
#print axioms AffineLinks.special
#print axioms AffineLinks.element_eq
#print axioms AffineLinks.scale_unit
#print axioms AffineLinks.exists_unit
